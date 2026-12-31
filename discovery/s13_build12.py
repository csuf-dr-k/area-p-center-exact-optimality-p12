"""p = 12 port (discovery/port_gen.py) of Research/ExactOptimalityP11/discovery/s13_build.py.

Build the P12Cert modules with at most N concurrent `lake build <module>:olean` processes (S0013).

Reused from Research/AttainmentP8/generators/build_cert.py:1 (build driver), with these changes (2026-12-12):
  * every build runs at niceness 19 (project policy; the P8 driver used 5);
  * a new build starts only while MemAvailable is above MINFREE GiB (memory gate);
  * the base module of this library is P12Cert.Base.
A module is started only when every module it imports has been built successfully, so concurrent Lake processes
never build the same module.  Each build's output goes to LOGDIR/<module>.log; a build counts as successful only
with exit status 0 and no line matching the warning/error pattern of verify.sh.  After a failure no new builds are
started (running ones finish).  Status (per-module seconds, peak RSS and result) is kept in LOGDIR/status.json, so a
rerun skips modules already built successfully.
S0013 (2026-12-14), after the out-of-memory incident of 2026-12-12: run the driver in its own systemd user scope with a
MemoryMax (see REPORT §6.10).  A build whose Lean process was killed (out of memory: exit code 137 / signal 9 in its
log) is not a failure: it is re-queued (at most --retries times) and restarted only while MemAvailable is above
--retryfree GiB.  With --keep-going a real failure does not stop the other (independent) builds.
S0013 (2026-12-15): with --maxload L a new build starts only while the 1-minute load average is below L, so a driver
with a large N fills the cores that other drivers leave free.

usage: python3 -I s13_build.py PLAN.json LOGDIR [N=8] [--minfree GiB] [--retryfree GiB] [--retries K] [--keep-going] [--maxload L]
       [--only M,M,...]
"""
import sys, os, json, re, time, subprocess
plan_f, logdir = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith('--') else 8
only = None
if '--only' in sys.argv: only = set(sys.argv[sys.argv.index('--only') + 1].split(','))
MINFREE = float(sys.argv[sys.argv.index('--minfree') + 1]) if '--minfree' in sys.argv else 40.0
RETRYFREE = float(sys.argv[sys.argv.index('--retryfree') + 1]) if '--retryfree' in sys.argv else 2 * MINFREE
RETRIES = int(sys.argv[sys.argv.index('--retries') + 1]) if '--retries' in sys.argv else 3
KEEP = '--keep-going' in sys.argv
MAXLOAD = float(sys.argv[sys.argv.index('--maxload') + 1]) if '--maxload' in sys.argv else 1e9   # S0013 2026-12-15
KILLED = re.compile(r'code 137|signal 9|Killed|killed by|out of memory', re.I)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # repository root (adapted for this repository)
os.makedirs(logdir, exist_ok=True)
plan = json.load(open(plan_f))
mods = {m['name']: m for m in plan['modules']}
if only: mods = {k: v for k, v in mods.items() if k in only}
stf = os.path.join(logdir, 'status.json')
status = json.load(open(stf)) if os.path.exists(stf) else {}
# a module counts as built only for the source hash it was built from (plan entries carry sha256)
done = {k for k, v in status.items() if v.get('ok') and (k not in mods or v.get('sha256') == mods[k].get('sha256'))}
if 'P12Cert.Base' not in mods: done.add('P12Cert.Base')   # built separately
WARN = re.compile(r'(^|\s)(warning|error):')
env = dict(os.environ); env['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + env['PATH']


def memavail():
    for l in open('/proc/meminfo'):
        if l.startswith('MemAvailable:'):
            return int(l.split()[1]) / 2 ** 20
    return 0.0


def downstream(name, memo={}):
    """estimated seconds of everything that waits for `name` (critical-path priority)"""
    if name in memo: return memo[name]
    users = [k for k, m in mods.items() if name in m['imports']]
    memo[name] = mods[name]['est'] + max([0] + [downstream(u) for u in users])
    return memo[name]


def peak_rss(lf):
    try:
        for l in open(lf):
            if 'Maximum resident set size' in l:
                return round(int(l.split()[-1]) / 2 ** 20, 2)
    except OSError:
        pass
    return None


running = {}; failed = []; tries = {}
t0 = time.time()
todo = [k for k in mods if k not in done]
print('modules to build', len(todo), 'already built', len(done & set(mods)), flush=True)
last_start = 0.0
while True:
    for name, (p, ts, lf) in list(running.items()):
        if p.poll() is None: continue
        del running[name]
        out = open(lf).read()
        bad = [l for l in out.splitlines() if WARN.search(l)]
        ok = p.returncode == 0 and not bad
        if not ok and KILLED.search(out) and tries.get(name, 0) < RETRIES:
            tries[name] = tries.get(name, 0) + 1
            os.replace(lf, lf + '.killed%d' % tries[name])
            print('KILL %s after %.0fs (attempt %d), re-queued' % (name, time.time() - ts, tries[name]), flush=True)
            continue
        status[name] = {'ok': ok, 'seconds': round(time.time() - ts, 1), 'exit': p.returncode, 'rss_gib': peak_rss(lf),
                        'issues': bad[:5], 'sha256': mods[name].get('sha256')}
        json.dump(status, open(stf, 'w'), indent=1)
        print('%s %s %.0fs rss %s GiB%s' % ('OK  ' if ok else 'FAIL', name, time.time() - ts, status[name]['rss_gib'],
                                          '' if ok else ' ' + repr(bad[:2])), flush=True)
        if ok: done.add(name)
        else: failed.append(name)
    if failed and not running and not KEEP: break
    left = [k for k in mods if k not in done and k not in running and k not in failed]
    if not left and not running: break
    if KEEP or not failed:
        ready = [k for k in left if all(i in done or i not in mods for i in mods[k]['imports'])]   # imports outside the plan are built separately
        ready.sort(key=lambda k: (k not in tries, -downstream(k)))
        # start at most one build per 20 s, so the memory gate sees the previous one grow
        free = memavail()
        if ready and (ready[0] in tries and free < RETRYFREE):
            ready = [k for k in ready if k not in tries]   # a re-queued (killed) build waits for more memory
        if ready and len(running) < N and free > MINFREE and time.time() - last_start > 20 and os.getloadavg()[0] < MAXLOAD:
            k = ready.pop(0)
            lf = os.path.join(logdir, k + '.log')
            p = subprocess.Popen(['/usr/bin/time', '-v', 'nice', '-n', '19', 'lake', 'build', k + ':olean'], cwd=ROOT,
                                 env=env, stdout=open(lf, 'w'), stderr=subprocess.STDOUT)
            running[k] = (p, time.time(), lf)
            last_start = time.time()
    time.sleep(5)
tot = time.time() - t0
print('finished: built %d, failed %s, wall %.0fs' % (len([k for k in mods if k in done]), failed, tot), flush=True)
sys.exit(1 if failed else 0)
