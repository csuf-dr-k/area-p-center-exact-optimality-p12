#!/usr/bin/env python3
"""p = 12 acceptance boxes for the far-field tree (DISCOVERY TOOLING; the Lean kernel checks `accOK t π A`).

For every labelled image m of the candidate (constants file: IMG) whose free center 10 lies within DIST of the K4
domain {y <= x, x + y <= 1}, find (t, pi) with symm t (IMG_m[pi i]) ~ BBN center i for all i (symm as in
parts/M_reduce.lean), and the largest box A with symI t (A[pi i]) inside BBN[i], rounded inward to doubles (doubles
>= 2^-11 lie on the SN = 625 * 2^64 grid).  Mirrors Lean `accOK` exactly in rational arithmetic.

usage: acc12.py CONSTS H_nf.lean OUTPREFIX [DIST]
writes OUTPREFIX.txt (engine accfile: K, then K boxes as hex doubles) and OUTPREFIX.json
(list of {m, t, pi, box: [[lo_num, hi_num] scaled by SN]}).
"""
import json, math, re, sys
from fractions import Fraction as Fr

SN = 625 * 2 ** 64
P, N = 12, 24
cpath, hpath, outp = sys.argv[1], sys.argv[2], sys.argv[3]
DIST = float(sys.argv[4]) if len(sys.argv) > 4 else 0.03

M = {}
for line in open(cpath):
    t = line.split()
    if t:
        M[t[0]] = t[2:]
NIMG = int(M['NIMG'][0])
IMG = [[float(x) for x in M['IMG'][m * N:(m + 1) * N]] for m in range(NIMG)]

src = open(hpath).read()
i0 = src.index('def BBN : List (ℚ × ℚ) := [')
seg = src[i0:src.index('\n', i0)]
nums = re.findall(r'\(\(\((\d+) : ℚ\) / (\d+)\), \(\((\d+) : ℚ\) / (\d+)\)\)', seg)
BBN = [(Fr(int(a), int(b)), Fr(int(c), int(d))) for a, b, c, d in nums]
assert len(BBN) == N, len(BBN)
BC = [((BBN[2 * i][0] + BBN[2 * i][1]) / 2, (BBN[2 * i + 1][0] + BBN[2 * i + 1][1]) / 2) for i in range(P)]


def symm(t, p):
    x, y = p
    return [(x, y), (1 - x, y), (x, 1 - y), (1 - x, 1 - y), (y, x), (1 - y, x), (y, 1 - x), (1 - y, 1 - x)][t]


# symm t p = (s0(p[a0]), s1(p[a1])): a = source coordinate, f = flip
SYM = [((0, 0), (1, 0)), ((0, 1), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 1)), ((1, 0), (0, 0)), ((1, 1), (0, 0)),
       ((1, 0), (0, 1)), ((1, 1), (0, 1))]
for t in range(8):
    p = (Fr(1, 7), Fr(2, 9))
    q = symm(t, p)
    for c in range(2):
        a, f = SYM[t][c]
        assert q[c] == (1 - p[a] if f else p[a])


def flipQ(I): return (1 - I[1], 1 - I[0])


def symI(t, X, Y):
    return [(X, Y), (flipQ(X), Y), (X, flipQ(Y)), (flipQ(X), flipQ(Y)), (Y, X), (flipQ(Y), X), (Y, flipQ(X)),
            (flipQ(Y), flipQ(X))][t]


def subQ(I, J): return J[0] <= I[0] and I[1] <= J[1]


def dn(q):
    x = float(q)
    while Fr(x) > q:
        x = math.nextafter(x, -math.inf)
    return x


def up(q):
    x = float(q)
    while Fr(x) < q:
        x = math.nextafter(x, math.inf)
    return x


res = []
for m in range(NIMG):
    x10, y10 = IMG[m][20], IMG[m][21]
    d = max(0.0, y10 - x10) / math.sqrt(2) + max(0.0, x10 + y10 - 1) / math.sqrt(2)
    if d > DIST:
        continue
    found = None
    for t in range(8):
        pts = [symm(t, (IMG[m][2 * k], IMG[m][2 * k + 1])) for k in range(P)]
        pi = []
        for i in range(P):
            k = min(range(P), key=lambda k: (pts[k][0] - float(BC[i][0])) ** 2 + (pts[k][1] - float(BC[i][1])) ** 2)
            if math.hypot(pts[k][0] - float(BC[i][0]), pts[k][1] - float(BC[i][1])) > 1e-6:
                break
            pi.append(k)
        if len(pi) == P and sorted(pi) == list(range(P)):
            found = (t, pi)
            break
    if found is None:
        print('image', m, 'no (t, pi)')
        continue
    t, pi = found
    A = [None] * N
    for i in range(P):
        k = pi[i]
        for c in range(2):          # output coordinate c of symm t comes from coordinate a of label k
            a, f = SYM[t][c]
            J = BBN[2 * i + c]
            I = flipQ(J) if f else J
            A[2 * k + a] = (I[0], I[1])
    Ad = [(up(lo), dn(hi)) for lo, hi in A]
    for lo, hi in Ad:
        assert lo < hi and lo >= 2 ** -11 and Fr(lo) * SN == int(Fr(lo) * SN) and Fr(hi) * SN == int(Fr(hi) * SN)
    Aq = [(Fr(lo), Fr(hi)) for lo, hi in Ad]
    for i in range(P):     # mirror of accOK
        X, Y = symI(t, Aq[2 * pi[i]], Aq[2 * pi[i] + 1])
        assert subQ(X, BBN[2 * i]) and subQ(Y, BBN[2 * i + 1]), (m, i)
    inside = all(Ad[v][0] <= IMG[m][v] <= Ad[v][1] for v in range(N))
    margin = min(min(IMG[m][v] - Ad[v][0], Ad[v][1] - IMG[m][v]) for v in range(N))
    print(f'image {m}: g {M["IMGG"][m]} center10 ({x10:.4f},{y10:.4f}) dist {d:.4f} t {t} pi {pi} '
          f'contains image {inside} margin {margin:.5f}')
    res.append(dict(m=m, t=t, pi=pi, box=[[int(Fr(lo) * SN), int(Fr(hi) * SN)] for lo, hi in Ad], dbox=Ad))

with open(outp + '.txt', 'w') as f:
    f.write('%d\n' % len(res))
    for r in res:
        f.write(' '.join(float.hex(lo) for lo, hi in r['dbox']) + '\n')
        f.write(' '.join(float.hex(hi) for lo, hi in r['dbox']) + '\n')
json.dump([dict(m=r['m'], t=r['t'], pi=r['pi'], box=r['box']) for r in res], open(outp + '.json', 'w'))
print('wrote', len(res), 'acceptance boxes')
