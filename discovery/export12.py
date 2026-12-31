"""Discovery (NOT a proof; NOT MECHANICALLY VERIFIED): constants file for loc12.cpp from the p = 12 handoff
JSON data (data only; no handoff script is executed or imported).

Inputs (read as data): HANDOFF/data/candidate.json (12 centers, 65 digits, radius R), HANDOFF/data/anchors.json
(ten rational anchors, denominator 10000, and the rational upper bound U = conditional_radius_upper >= R).

Labels: anchor k = the k-th anchor of anchors.json (k = 0..9), in the file order
  (0,0) (0,1) (1,0) (1,1) (0.5805,1) (0.4195,0) (1,0.5805) (0.6483,0.3517) (0,0.4195) (0.3517,0.6483);
label k < 10 = the center owning anchor k, labels 10, 11 = the two FREE centers.

Threshold: T = U^2 rounded UP to 10 decimals (same convention as p = 11's loc11_consts.txt, where T = R11^2
rounded up to 10 decimals); override with a third argument.

Labelled images (all exact optimal coverings of the search space, assuming the candidate is the unique optimum up
to D4): for every g in D4 (loc11's encoding: bit 0 swap x<->y, then bit 1 x -> 1-x, then bit 2 y -> 1-y) and
every assignment of image centers to anchors with |center - anchor|^2 <= T (all assignments enumerated; they are
automatically injective because the anchors are pairwise farther apart than 2U), the two remaining centers are
the free labels 10, 11 in both orders.  Exact duplicates (g and g o inversion give the same set) are removed.

Output keys: T, TSTAR (= R^2), ANCH (20), CAND (24, base labelled candidate), NIMG, IMG (NIMG*24),
IMGG (D4 element of each image).  Diagnostics go to stdout.
usage: python -I export12.py HANDOFF_DATA_DIR OUT_CONSTS [T]
"""
import itertools
import json
import sys
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 80
DD, OUT = sys.argv[1], sys.argv[2]
C = json.load(open(DD + '/candidate.json'))
AJ = json.load(open(DD + '/anchors.json'))
P, NA = 12, 10
F = [(mp.mpf(x), mp.mpf(y)) for x, y in C['centers']]
assert len(F) == P
R = mp.mpf(C['radius']); R2 = mp.mpf(C['squared_radius'])
assert abs(R * R - R2) < mp.mpf(10) ** -60
un, ud = AJ['conditional_radius_upper'].split('/')
Uq = Fraction(int(un), int(ud)); U = mp.mpf(int(un)) / int(ud)
assert R <= U, (R, U)
den = AJ['denominator']
Aq = [(Fraction(a, den), Fraction(b, den)) for a, b in AJ['integer_coordinates']]
assert len(Aq) == NA
A = [(mp.mpf(a.numerator) / a.denominator, mp.mpf(b.numerator) / b.denominator) for a, b in Aq]
# exact anchor separation
md = min((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 for a, b in itertools.combinations(Aq, 2))
assert md == Fraction(2199289, 12500000) and md > 4 * Uq * Uq, md
print('anchors: min pairwise squared distance %s = %.10f > 4U^2 = %.10f' % (md, float(md), float(4 * Uq * Uq)))
# inversion symmetry of the candidate data
for i in range(6):
    for h in range(2):
        assert abs(F[i + 6][h] - (1 - F[i][h])) < mp.mpf(10) ** -60

if len(sys.argv) > 3:
    Tstr = sys.argv[3]
else:
    Tstr = mp.nstr(mp.ceil(U * U * mp.mpf(10) ** 10) / mp.mpf(10) ** 10, 12)
T = mp.mpf(Tstr)
assert T >= U * U >= R2
print('R   = %s' % mp.nstr(R, 40))
print('U   = %s' % mp.nstr(U, 40))
print('R^2 = %s' % mp.nstr(R2, 40))
print('T   = %s  (T - R^2 = %.3e)' % (Tstr, float(T - R2)))


# covering radius of the candidate (max over all corner / side-pair / triple tie points in Q of the nearest
# distance; the maximum of the nearest-center distance on Q is attained at one of them)
def covrad2(G):
    pts = [(mp.mpf(i), mp.mpf(j)) for i in (0, 1) for j in (0, 1)]
    for i, j in itertools.combinations(range(len(G)), 2):
        (x1, y1), (x2, y2) = G[i], G[j]
        for b in (0, 1):
            if x2 != x1:
                pts.append((((x2 ** 2 + (b - y2) ** 2) - (x1 ** 2 + (b - y1) ** 2)) / (2 * (x2 - x1)), mp.mpf(b)))
            if y2 != y1:
                pts.append((mp.mpf(b), (((b - x2) ** 2 + y2 ** 2) - ((b - x1) ** 2 + y1 ** 2)) / (2 * (y2 - y1))))
    for i, j, k in itertools.combinations(range(len(G)), 3):
        (xi, yi), (xj, yj), (xk, yk) = G[i], G[j], G[k]
        a00, a01, a10, a11 = 2 * (xj - xi), 2 * (yj - yi), 2 * (xk - xi), 2 * (yk - yi)
        b0, b1 = xj ** 2 + yj ** 2 - xi ** 2 - yi ** 2, xk ** 2 + yk ** 2 - xi ** 2 - yi ** 2
        det = a00 * a11 - a01 * a10
        if det != 0:
            pts.append(((b0 * a11 - a01 * b1) / det, (a00 * b1 - a10 * b0) / det))
    best = mp.mpf(0)
    for (px, py) in pts:
        if 0 <= px <= 1 and 0 <= py <= 1:
            best = max(best, min((px - x) ** 2 + (py - y) ** 2 for x, y in G))
    return best


cr2 = covrad2(F)
print('candidate covering radius^2 - R^2 = %.3e' % float(cr2 - R2))
assert abs(cr2 - R2) < mp.mpf(10) ** -50


def gapply(g, p):
    x, y = p
    if g & 1: x, y = y, x
    if g & 2: x = 1 - x
    if g & 4: y = 1 - y
    return (x, y)


NAMES = {0: 'id', 1: 'swap(diag)', 2: 'x->1-x', 3: 'rot', 4: 'y->1-y', 5: 'rot^-1', 6: 'inversion', 7: 'antidiag'}
# anchor-set stabilizer in D4 (exact rational check) and the induced anchor-label permutations
print('anchor-set stabilizer in D4:')
for g in range(8):
    im = []
    for a in Aq:
        x, y = a
        if g & 1: x, y = y, x
        if g & 2: x = 1 - x
        if g & 4: y = 1 - y
        im.append((x, y))
    if sorted(im) == sorted(Aq):
        print('  g=%d (%s): anchor k -> anchor %s' % (g, NAMES[g], [Aq.index(p) for p in im]))
d2 = lambda p, q: (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
# base labelling (identity image)
base = []
for k in range(NA):
    o = [i for i in range(P) if d2(F[i], A[k]) <= T]
    assert len(o) == 1, (k, o)
    base.append(o[0])
free = [i for i in range(P) if i not in base]
assert len(free) == 2
base += free
print('base labelling (label -> handoff center): %s' % base)
CAND = [F[i] for i in base]
# labelled images
IMG, IMGG, INFO = [], [], []
close = mp.mpf(1)
for g in range(8):
    S = [gapply(g, p) for p in F]
    owners = []
    for k in range(NA):
        o = [i for i in range(P) if d2(S[i], A[k]) <= T]
        for i in range(P):
            dd = d2(S[i], A[k])
            if abs(dd - R2) > mp.mpf(10) ** -40: close = min(close, abs(dd - R2))
        owners.append(o)
    nlab = 0
    for asg in itertools.product(*owners):
        if len(set(asg)) < NA: continue
        fr = [i for i in range(P) if i not in asg]
        for fo in (fr, fr[::-1]):
            lab = list(asg) + fo
            v = [c for i in lab for c in S[i]]
            dup = any(max(abs(a - b) for a, b in zip(v, w)) < mp.mpf(10) ** -40 for w in IMG)
            nlab += 1
            if dup: continue
            IMG.append(v); IMGG.append(g); INFO.append((g, lab))
    print('g=%d (%-10s) owners per anchor %s -> %d labelled configurations' % (g, NAMES[g], owners, nlab))
print('closest non-tight |center-anchor|^2 - R^2 over all images: %.4e' % float(close))
print('distinct labelled images: %d' % len(IMG))
for m, (g, lab) in enumerate(INFO):
    fx, fy = IMG[m][20], IMG[m][21]
    k4 = fy <= fx and fx + fy <= 1
    inv = fx <= mp.mpf(1) / 2
    print('  image %2d: g=%d labels->centers %s  free10=(%.4f,%.4f) in K4 domain %d, in inversion domain %d' % (m, g, lab, float(fx), float(fy), k4, inv))
with open(OUT, 'w') as out:
    out.write('T 1 %s\n' % Tstr)
    out.write('TSTAR 1 %s\n' % mp.nstr(R2, 30))
    out.write('ANCH 20 ' + ' '.join('%s %s' % (mp.nstr(x, 20), mp.nstr(y, 20)) for x, y in A) + '\n')
    out.write('CAND 24 ' + ' '.join('%s %s' % (mp.nstr(x, 25), mp.nstr(y, 25)) for x, y in CAND) + '\n')
    out.write('NIMG 1 %d\n' % len(IMG))
    out.write('IMG %d ' % (24 * len(IMG)) + ' '.join(mp.nstr(c, 25) for v in IMG for c in v) + '\n')
    out.write('IMGG %d ' % len(IMG) + ' '.join(str(g) for g in IMGG) + '\n')
print('wrote', OUT)
