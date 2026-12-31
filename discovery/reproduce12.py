#!/usr/bin/env python3
"""Regenerate chosen tasks of the p = 12 far-field search and compare them with the published library.  (Written 2026-12-31.)
usage: python3 reproduce12.py [--random N] [--seed S] [--max-seconds T] [--threads K] [--work DIR] [TASK ...]     (run in discovery/)

For every chosen task (0 .. 3337, see data/tasks.csv) the search program is run with the original options; its output is replayed in
exact arithmetic and written as Lean modules by s13_gen12.py; every definition and theorem must then occur word for word in the
modules of ../cert/P12Cert that hold the task (data/plans.json).  The first call compiles the search program and computes the skeleton
(about 5 minutes of CPU time); later calls reuse both.
A difference does not affect the proof, which is checked by the Lean kernel: another processor or compiler may round differently
and lead the search to another, equally valid certificate."""
import argparse, csv, hashlib, json, os, random, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
CONSTS, MFIX = 'runs/ff12/loc12_consts.txt', 'runs/eng12/prod/mfix'
OPTS = open('runs/eng12/opts_prod.txt').read().split()
SKELETON = {'skel': '6de4413133656356a1e82ab8c4a8043238f835aa043b3b7af53451caefd20740', 'tasks': '72d2fbda5adf4da765a4059e3340f5bf21cff4bf9f491b22c6f27c64c92b8abf'}
DECL = re.compile(r'^(?:set_option .*\n)*(?:noncomputable )?(?:def|theorem|abbrev|lemma) ')


def run(cmd, log):
    with open(log, 'a') as f:
        if subprocess.call(['nice', '-n', '19'] + cmd, stdout=f, stderr=subprocess.STDOUT, env=dict(os.environ, OMP_NUM_THREADS='1')):
            sys.exit('FAILED: %s   (see %s)' % (' '.join(cmd)[:300], log))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--random', type=int, default=0, metavar='N'); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--max-seconds', type=float, default=60, help='random choice only among tasks whose recorded search time is at most this')
    ap.add_argument('--threads', type=int, default=2); ap.add_argument('--work', default='runs/reproduce'); ap.add_argument('task', nargs='*')
    a = ap.parse_args()
    T = {r['task']: r for r in csv.DictReader(open('data/tasks.csv'))}
    ids = list(dict.fromkeys(a.task))
    if a.random: ids += random.Random(a.seed).sample([i for i in T if i not in ids and int(T[i]['relaxation_leaves']) and float(T[i]['seconds']) <= a.max_seconds], a.random)
    if not ids or any(i not in T for i in ids): sys.exit('give task numbers from data/tasks.csv or --random N')
    if any(T[i]['run'] != 'single run' for i in ids): sys.exit('tasks 2327 and 2411 were split; see REGENERATION.md')
    W = a.work; os.makedirs(W, exist_ok=True); nt = str(a.threads)

    # search program and skeleton
    if not os.path.exists('loc12m'): run('g++ -O2 -march=native -std=c++17 -pthread -o loc12m loc12m.cpp'.split(), W + '/compile.log')
    if not os.path.exists(W + '/sk14.tasks'):
        print('skeleton ...', flush=True); run(['./loc12m', 'skel', CONSTS, '14', nt, W + '/sk14', *OPTS], W + '/sk14.log')
    same = all(hashlib.sha256(open(f'{W}/sk14.{k}', 'rb').read()).hexdigest() == h for k, h in SKELETON.items())
    print('skeleton:', 'identical to the original' if same else 'DIFFERENT from the original (see the note in the docstring)')
    box = {t.split('\n', 1)[0].strip(): 'TASK ' + t for t in open(W + '/sk14.tasks').read().split('TASK ')[1:]}

    # search, exact export, Lean modules
    em, out = W + '/emit', W + '/wave'; os.makedirs(em, exist_ok=True)
    todo = [i for i in ids if not (os.path.exists(f'{em}/{i}.txt') and 'ENDTASK' in open(f'{em}/{i}.txt').read()[-300:])]
    if todo:
        open(W + '/todo.tasks', 'w').write(''.join(box[i] for i in todo)); print(len(todo), 'tasks ...', flush=True)
        run(['./loc12m', 'emit', CONSTS, W + '/todo.tasks', nt, '400000', em, *OPTS], W + '/emit.log')
    shutil.rmtree(out, ignore_errors=True)
    run([sys.executable, 's13_gen12.py', 'wave', W + '/sk14.skel', em, out, '--wave', '0', '--tasks', ','.join(ids), '--mfix', MFIX, '--nproc', nt, '--mmaxcost', '900'], W + '/gen.log')

    # comparison with the library
    where, lib, res = {}, {}, {i: [0, 0] for i in ids}
    for p in json.load(open('data/plans.json')):
        for m in p['modules']:
            for t in m.get('tasks') or []: where.setdefault(str(t), []).append(m['name'].split('.')[1])
            u = re.match(r'P12Cert\.(W\d\d)([UTP])', m['name'])
            if u and u[2] != 'T' and not m.get('tasks'): where.setdefault(u[1], []).append(m['name'].split('.')[1])
    for f in sorted(os.listdir(out + '/P12Cert')):
        s = open(f'{out}/P12Cert/{f}').read()
        for d in s[s.index('namespace P12'):].split('\n\n'):
            if not DECL.match(d): continue
            i = re.search(r'\bt(\d+)', d)[1]; res[i][0] += 1
            cand = where[i] + where.get(where[i][0][:3], [])     # the task's module first, then the parts of its wave
            for m in cand:
                if m not in lib: lib[m] = open(f'../cert/P12Cert/{m}.lean').read()
                if d.strip() in lib[m]: res[i][1] += 1; break
    good = 0
    for i in ids:
        n, hit = res[i]; ok = n > 0 and n == hit; good += ok
        print('task', i, 'relaxation leaves', T[i]['relaxation_leaves'], '| declarations', n, 'found in the library', hit, 'module', where[i][0], '' if ok else 'DIFFERENT')
    print('identical tasks: %d of %d; declarations compared: %d' % (good, len(ids), sum(r[0] for r in res.values()))); sys.exit(0 if good == len(ids) else 1)


main()
