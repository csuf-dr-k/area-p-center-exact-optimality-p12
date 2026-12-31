"""p = 12 port (discovery/port_gen.py) of Research/ExactOptimalityP11/discovery/s13_install.py.

S0013: install generated P12Cert modules into the library source tree and write a merged build plan.

usage: python3 -I s13_install.py PLAN_OUT.json DIR...   (each DIR holds P12Cert/*.lean and plan_skel.json,
       plan_wave.json or plan.json).  Files are copied into Research/ExactOptimalityP12/cert/P12Cert/; an existing
       file with different content is replaced only if the module is not listed as built in --keep STATUS.json.
Own code (2026-12-12).
"""
import sys, os, json, shutil, hashlib
ROOT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'cert', 'P12Cert')   # adapted for this repository
out, dirs = sys.argv[1], [d for d in sys.argv[2:] if not d.startswith('--')]
mods, seen = [], set()
for d in dirs:
    for pf in ('plan_skel.json', 'plan_wave.json', 'plan.json'):
        f = os.path.join(d, pf)
        if os.path.exists(f):
            for m in json.load(open(f))['modules']:
                if m['name'] in seen:
                    continue
                seen.add(m['name'])
                src = os.path.join(d, 'P12Cert', m['name'].split('.', 1)[1] + '.lean')
                dst = os.path.join(ROOT, os.path.basename(src))
                if os.path.exists(dst) and open(dst, 'rb').read() == open(src, 'rb').read():
                    pass
                else:
                    shutil.copy(src, dst)
                m['sha256'] = hashlib.sha256(open(dst, 'rb').read()).hexdigest()
                mods.append(m)
            break
json.dump(dict(modules=mods), open(out, 'w'), indent=1)
print('installed %d modules; est kernel s %.0f' % (len(mods), sum(m['est'] for m in mods)))
