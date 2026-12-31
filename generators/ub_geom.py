"""Shared geometry of the p = 12 candidate (split out of gen_ub.py, own code, 2026-12-11).
Reads only handoff *data* (candidate.json, vertices.json)."""
import sys, os, json, itertools, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp
from pex import V as Var, C, orient, sqd, circ, vars_of

mp.mp.dps = 60
HD = os.path.join(HERE, '..', 'handoff', 'data')
cand = json.load(open(os.path.join(HD, 'candidate.json')))
VJ = json.load(open(os.path.join(HD, 'vertices.json')))['vertices']
ROOT = [mp.mpf(s) for s in cand['root_vector']]
assert len(ROOT) == 45
env = {i: ROOT[i] for i in range(45)}
R = [Var(i) for i in range(45)]
C0, C1 = C(0), C(1)
P = 12
FA = [(R[2 * i], R[2 * i + 1]) for i in range(6)] + [(1 - R[2 * i], 1 - R[2 * i + 1]) for i in range(6)]
FL = ['(rv %d, rv %d)' % (2 * i, 2 * i + 1) for i in range(6)] + \
     ['(1 - rv %d, 1 - rv %d)' % (2 * i, 2 * i + 1) for i in range(6)]
tA = R[12]
CONT = [(c['witness'], c['center']) for c in cand['contacts']]
assert len(CONT) == 21

def pt(sx, sy):
    """vertex from coordinate specs: int constant, ('v', k) or ('1-v', k)."""
    def one(s):
        if isinstance(s, int): return C(s), '%d' % s
        if s[0] == 'v': return R[s[1]], 'rv %d' % s[1]
        return 1 - R[s[1]], '1 - rv %d' % s[1]
    (ax, lx), (ay, ly) = one(sx), one(sy)
    return (ax, ay), '(%s, %s)' % (lx, ly)

# vertex id -> (coordinate specs, sides, (witness, inverted))
TAB = {
    0: ((0, 0), {'x0', 'y0'}, (0, False)),
    1: ((0, 1), {'x0', 'y1'}, (3, False)),
    2: ((1, 0), {'x1', 'y0'}, (3, True)),
    3: ((1, 1), {'x1', 'y1'}, (0, True)),
    4: ((('v', 15), 1), {'y1'}, (4, False)),
    5: ((0, ('v', 14)), {'x0'}, (2, False)),
    6: ((('1-v', 21), 1), {'y1'}, (8, True)),
    7: ((('1-v', 16), 1), {'y1'}, (5, True)),
    8: ((1, ('1-v', 13)), {'x1'}, (1, True)),
    9: ((0, ('v', 13)), {'x0'}, (1, False)),
    10: ((('1-v', 15), 0), {'y0'}, (4, True)),
    11: ((1, ('1-v', 14)), {'x1'}, (2, True)),
    12: ((('v', 21), 0), {'y0'}, (8, False)),
    13: ((('v', 16), 0), {'y0'}, (5, False)),
    14: ((('v', 17), ('v', 18)), set(), (6, False)),
    18: ((('1-v', 22), ('1-v', 23)), set(), (9, True)),
    19: ((('1-v', 19), ('1-v', 20)), set(), (7, True)),
    20: ((('v', 19), ('v', 20)), set(), (7, False)),
    22: ((('v', 22), ('v', 23)), set(), (9, False)),
    23: ((('1-v', 17), ('1-v', 18)), set(), (6, True)),
}
NV = len(VJ)
assert NV == 26
INC = [VJ[j]['owners'] for j in range(NV)]
VA, VL, SIDES, CIRC = [None] * NV, [None] * NV, [set() for _ in range(NV)], {}
for j in range(NV):
    if j in TAB:
        (sx, sy), sd, _ = TAB[j]
        VA[j], VL[j] = pt(sx, sy)
        SIDES[j] = sd
        assert VJ[j]['tight'], j
    else:
        assert not VJ[j]['tight'] and len(INC[j]) == 3, j
        for perm in itertools.permutations(INC[j]):
            if perm[0] != min(INC[j]): continue
            if orient(FA[perm[0]], FA[perm[1]], FA[perm[2]]).ev(env) > 0:
                CIRC[j] = list(perm); break
        VA[j] = circ(*[FA[k] for k in CIRC[j]])
        VL[j] = 'circ F%d F%d F%d' % tuple(CIRC[j])
for j in range(NV):
    for n in range(2):
        assert abs(VA[j][n].ev(env) - mp.mpf(VJ[j]['point'][n])) < mp.mpf(10) ** -14, (j, n)
    for i in INC[j]:
        d = sqd(VA[j], FA[i]).ev(env) - tA.ev(env)
        assert (abs(d) < mp.mpf(10) ** -50) if j in TAB else d < -mp.mpf(10) ** -4, (j, i, d)
# every center's nearest-other check: owners of a vertex are exactly the nearest centers
for j in range(NV):
    ds = sorted((sqd(VA[j], FA[i]).ev(env), i) for i in range(P))
    near = sorted(i for dd, i in ds if dd - ds[0][0] < mp.mpf(10) ** -40)
    assert near == sorted(INC[j]), (j, near, INC[j])

# cells of F0..F5: owned vertices in counter-clockwise order
CELLS = []
for i in range(6):
    J = [j for j in range(NV) if i in INC[j]]
    cx = sum(VA[j][0].ev(env) for j in J) / len(J)
    cy = sum(VA[j][1].ev(env) for j in J) / len(J)
    J.sort(key=lambda j: mp.atan2(VA[j][1].ev(env) - cy, VA[j][0].ev(env) - cx))
    # start at a tight vertex
    k0 = min(k for k in range(len(J)) if J[k] in TAB)
    CELLS.append(J[k0:] + J[:k0])

