#!/usr/bin/env python3
"""p = 12 port (discovery/port_export.py) of Research/ExactOptimalityP11/discovery/s12_export.py.

S0012: export audited far-field relaxation leaves (engine dump, option dumpm=) as exact certificates for the
Lean leaf checker P12.chkLeaf (leaf/LeafCore.lean).

DISCOVERY TOOLING.  Every check here mirrors a Bool check of the Lean checker in exact rational arithmetic, only
to construct data that will pass; the verification is the Lean kernel check `chkLeaf B c = true` (decide +kernel).

usage: s12_export.py DUMP OUT.lean [--leaves 0,1,...] [--core leaf/LeafCore.lean] [--stats OUT.json]
                     [--prefix NAME] [--noheader] [--profile]
"""
import json, math, sys, time
from fractions import Fraction as Fr

THq = Fr(409155354, 10 ** 10)
RLq = Fr(26717, 800000)
Z = Fr(0)


class Fail(Exception):
    pass


def hexf(s):
    return Fr(float.fromhex(s))


def dy_down(x, bits):
    return Fr(math.floor(Fr(x) * 2 ** bits), 2 ** bits)


def dy_up(x, bits):
    return Fr(math.ceil(Fr(x) * 2 ** bits), 2 ** bits)


# ----------------------------------------------------------------------------------------------- dump parser
def parse(path):
    leaves, cur, c = [], None, None
    for line in (path if isinstance(path, list) else open(path)):   # S0013: or a list of lines
        t = line.split()
        if not t:
            continue
        k = t[0]
        if k == 'LEAF':
            cur = {'W': [], 'certs': []}
            leaves.append(cur)
        elif k == 'BOX':
            v = [hexf(x) for x in t[1:]]
            cur['box'] = [(v[2 * i], v[2 * i + 1]) for i in range(24)]
        elif k == 'RLO':
            cur['rlo'] = float.fromhex(t[1])
        elif k == 'T2':
            cur['T2'] = float.fromhex(t[1])
        elif k == 'WIT':
            a = t[1:]
            cur['W'].append(dict(q=int(a[0]), kind=int(a[1]), ban=int(a[2]), used=int(a[3]), relu=int(a[4]),
                                 drank=int(a[5]), nown=int(a[6]), own=[int(a[7]), int(a[8]), int(a[9])],
                                 nalt=int(a[10]), alt=[int(x) for x in a[11:15]], dep=int(a[15]), sd=int(a[16]),
                                 dr=int(a[17]), ti=int(a[18]), tj=int(a[19]), tsg=int(a[20]), kl=hexf(a[21]),
                                 kh=hexf(a[22]), lo=(hexf(a[23]), hexf(a[24])), hi=(hexf(a[25]), hexf(a[26]))))
        elif k == 'CERT':
            c = {'ch': [int(x) for x in t[3:3 + int(t[2])]]}
            cur['certs'].append(c)
        elif k == 'LB':
            c['lb'] = float.fromhex(t[1])
        elif k == 'CW':
            c['wi'] = [int(x) for x in t[2:]]
        elif k == 'CC':
            n = int(t[1])
            c['cc'] = [(int(t[2 + 3 * i]), int(t[3 + 3 * i]), float.fromhex(t[4 + 3 * i])) for i in range(n)]
        elif k == 'CX':
            c['x'] = [float.fromhex(x) for x in t[2:]]
    return leaves


# ----------------------------------------------------------------------------------- PE mirror (parts/B_iv)
def V(i): return ('var', i)
def C(q): return ('cst', Fr(q))
def ADD(a, b): return ('add', a, b)
def SUB(a, b): return ('sub', a, b)
def MUL(a, b): return ('mul', a, b)
def SQ(a): return ('sq', a)


def iv(B, e):
    op = e[0]
    if op == 'cst':
        return (e[1], e[1])
    if op == 'var':
        return B[e[1]] if e[1] < len(B) else (Z, Z)
    if op == 'sq':
        a = iv(B, e[1])
        if 0 <= a[0]:
            return (a[0] * a[0], a[1] * a[1])
        if a[1] <= 0:
            return (a[1] * a[1], a[0] * a[0])
        return (Z, max(a[0] * a[0], a[1] * a[1]))
    a, b = iv(B, e[1]), iv(B, e[2])
    if op == 'add':
        return (a[0] + b[0], a[1] + b[1])
    if op == 'sub':
        return (a[0] - b[1], a[1] - b[0])
    if op == 'mul':
        p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
        return (min(min(p[0], p[1]), min(p[2], p[3])), max(max(p[0], p[1]), max(p[2], p[3])))
    raise ValueError(op)


def posB(B, e):
    return iv(B, e)[0] > 0


# tip expressions (leaf/parts/L5_tip.lean)
eDx = SUB(V(2), V(0))
eDy = SUB(V(3), V(1))
eL2 = ADD(SQ(eDx), SQ(eDy))
eR2 = MUL(eL2, ADD(C(Fr(1, 4)), SQ(V(4))))
eINF = SUB(eR2, C(THq))
eLOW = SUB(C(RLq), eR2)
def eLx(s): return ADD(MUL(C(Fr(1, 2)), ADD(V(0), V(2))), MUL(V(4), MUL(C(s), eDy)))
def eLy(s): return SUB(MUL(C(Fr(1, 2)), ADD(V(1), V(3))), MUL(V(4), MUL(C(s), eDx)))
eAx, eAy, eBx, eBy = SUB(V(0), V(5)), SUB(V(1), V(6)), SUB(V(2), V(5)), SUB(V(3), V(6))
def eTm(s): return MUL(C(2 * s), V(4))
def eF1(s): return ADD(ADD(MUL(eAx, eBx), MUL(eAy, eBy)), MUL(eTm(s), SUB(MUL(eAx, eBy), MUL(eAy, eBx))))
def eF2(s): return ADD(MUL(eAx, ADD(eBx, MUL(eTm(s), eBy))), MUL(eAy, SUB(eBy, MUL(eTm(s), eBx))))
def eF3(s): return ADD(MUL(eBx, SUB(eAx, MUL(eTm(s), eAy))), MUL(eBy, ADD(eAy, MUL(eTm(s), eAx))))
def eD2(s): return SUB(ADD(SQ(SUB(eLx(s), V(5))), SQ(SUB(eLy(s), V(6)))), C(THq))
def goalEs(g): return [eINF, eLOW, g]
def sepEs(s): return [eINF, eLOW, eF1(s), eF2(s), eF3(s), eD2(s)]


def build_tree(es, B, cap=20000, maxd=40, nsplit=5):
    """Bisection tree (engine tip_tree rule: widest of the first five variables, mu weighted 1/2)."""
    cnt = [0, 0]

    def rec(B, d):
        cnt[0] += 1
        if cnt[0] > cap:
            raise Fail('tree cap')
        if any(posB(B, e) for e in es):
            cnt[1] += 1
            return 'L'
        if d >= maxd:
            raise Fail('tree depth')
        q, bw = 0, Fr(-1)
        for k in range(nsplit):
            w = (B[k][1] - B[k][0]) * (Fr(1, 2) if k == 4 else 1)
            if w > bw:
                bw, q = w, k
        mid = (B[q][0] + B[q][1]) / 2
        B1, B2 = list(B), list(B)
        B1[q] = (B[q][0], mid)
        B2[q] = (mid, B[q][1])
        return ('N', q, rec(B1, d + 1), rec(B2, d + 1))

    t = rec(list(B), 0)
    return t, cnt[1]


# ---------------------------------------------------------------------------- facts, boxes, symmetries
class Fact:
    def __init__(self, X, Y, cs, alts):
        self.X, self.Y, self.cs, self.alts = X, Y, list(cs), list(alts)


def mkFact(X, Y, cs, alts):
    return Fact(X, Y, cs + [alts[0]], []) if len(alts) == 1 else Fact(X, Y, cs, alts)


def gX(B, k): return B[2 * k]
def gY(B, k): return B[2 * k + 1]


def gap(I, J):
    return max(Z, max(J[0] - I[1], I[0] - J[1]))


def bsep(X, Y, MX, MY, T):
    return T < gap(X, MX) ** 2 + gap(Y, MY) ** 2


def flipI(b, I):
    return (1 - I[1], 1 - I[0]) if b else I


def trbox(T, I, J):
    sw, fx, fy = T
    return (flipI(fx, J if sw else I), flipI(fy, I if sw else J))


def tribox(T, I, J):
    sw, fx, fy = T
    return (flipI(fy, J), flipI(fx, I)) if sw else (flipI(fx, I), flipI(fy, J))


TR = {(0, 0): (0, 0, 0), (0, 1): (0, 1, 0), (1, 0): (0, 0, 1), (1, 1): (0, 1, 1),
      (2, 0): (1, 0, 0), (2, 1): (1, 1, 0), (3, 0): (1, 0, 1), (3, 1): (1, 1, 1)}

ANCQ = [(Fr(0), Fr(0)), (Fr(0), Fr(1)), (Fr(1), Fr(0)), (Fr(1), Fr(1)), (Fr(5805, 10000), Fr(1)),
        (Fr(4195, 10000), Fr(0)), (Fr(1), Fr(5805, 10000)), (Fr(6483, 10000), Fr(3517, 10000)),
        (Fr(0), Fr(4195, 10000)), (Fr(3517, 10000), Fr(6483, 10000))]   # P12.anchorQ, labels 0..9


def anc_facts():
    return [Fact((a[0], a[0]), (a[1], a[1]), [k], []) for k, a in enumerate(ANCQ)]


# ------------------------------------------------------------------------------------------------ steps
def step_fix(B, w):
    px, py, f = w['lo'][0], w['lo'][1], w['own'][0]
    if not (0 <= px <= 1 and 0 <= py <= 1):
        raise Fail('fix outside Q')
    for m in range(12):
        if m != f and not bsep((px, px), (py, py), gX(B, m), gY(B, m), THq):
            raise Fail('fix sep')
    return ('fix', px, py, f), Fact((px, px), (py, py), [f], []), 10


SEGTS = [Fr(q, 8) for q in range(1, 9)]


def segBox(I, J, t0, t1):
    lo = min((1 - t0) * I[0] + t0 * J[0], (1 - t1) * I[0] + t1 * J[0])
    hi = max((1 - t0) * I[1] + t0 * J[1], (1 - t1) * I[1] + t1 * J[1])
    return (lo, hi)


def step_seg(B, i, j):
    t0 = Z
    for t1 in SEGTS:
        sx, sy = segBox(gX(B, i), gX(B, j), t0, t1), segBox(gY(B, i), gY(B, j), t0, t1)
        for m in range(12):
            if m not in (i, j) and not bsep(sx, sy, gX(B, m), gY(B, m), THq):
                raise Fail('seg sep')
        t0 = t1
    Xi, Xj, Yi, Yj = gX(B, i), gX(B, j), gY(B, i), gY(B, j)
    f = Fact(((Xi[0] + Xj[0]) / 2, (Xi[1] + Xj[1]) / 2), ((Yi[0] + Yj[0]) / 2, (Yi[1] + Yj[1]) / 2), [i, j], [])
    return ('seg', i, j, SEGTS), f, 10 * 8


def side_pieces(B, T, k, cm, klo, nr, bits=40):
    K = trbox(T, gX(B, k), gY(B, k))
    ylo, yhi = max(Z, K[1][0]), K[1][1]
    rlo, R = math.sqrt(float(RLq)), math.sqrt(float(THq))
    rho = [RLq] + [dy_down((rlo + (R - rlo) * p / nr) ** 2, 30) for p in range(1, nr)] + [THq]
    ps, a0s, a1s, checks = [], [], [], 0
    for p in range(nr):
        ra, rb = rho[p], rho[p + 1]
        v = ra - yhi ** 2
        wmin = Z if v <= 0 else dy_down(math.sqrt(v), bits)
        while wmin > 0 and wmin ** 2 > v:
            wmin -= Fr(1, 2 ** bits)
        v2 = rb - ylo ** 2
        wmax = dy_up(math.sqrt(max(float(v2), 0.0)), bits)
        while wmax ** 2 < v2:
            wmax += Fr(1, 2 ** bits)
        a0, a1 = max(klo, K[0][0] + wmin), K[0][1] + wmax
        ps.append((rb, wmin, wmax))
        if a1 < a0:
            continue
        if not (0 <= a0 and a1 < 1):
            raise Fail('side end')
        for m in range(12):
            if m in (k, cm):
                continue
            checks += 1
            M = trbox(T, gX(B, m), gY(B, m))
            if not bsep((a0, a1), (Z, Z), M[0], M[1], rb):
                raise Fail('side sep')
        a0s.append(a0)
        a1s.append(a1)
    if not a0s:
        return ps, Z, Z, checks
    return ps, min(a0s), max(a1s), checks


def step_side(B, F, w, qf):
    T = TR[(w['sd'], w['dr'])]
    k, cm = w['own'][0], w['own'][1]
    f = F[qf]
    S = trbox(T, f.X, f.Y)
    if S[1] != (Z, Z) or k not in f.cs:
        raise Fail('side start')
    last = None
    for nr in (1, 2, 3, 6):
        try:
            ps, x0, x1, checks = side_pieces(B, T, k, cm, S[0][0], nr)
            last = None
            break
        except Fail as e:
            last = e
    if last is not None:
        raise last
    X, Y = tribox(T, (x0, x1), (Z, Z))
    return ('side', T, k, cm, qf, x0, x1, ps), Fact(X, Y, [k, cm], []), checks


def step_tip(B, F, w, qm, bits=30):
    i, j = w['ti'], w['tj']
    sgb = w['tsg'] < 0            # sigma = -tsg; sgn true = +1
    s = Fr(1) if sgb else Fr(-1)
    alts = [w['own'][2]] if w['nown'] == 3 else w['alt'][:w['nalt']]
    f = F[qm]
    if i not in f.cs or j not in f.cs:
        raise Fail('tip meet')

    def reg(lo, hi):
        a = Z if lo <= 0 else max(Z, dy_down(lo, bits) - Fr(1, 2 ** bits))
        b = Fr(1) if hi >= 1 else min(Fr(1), dy_up(hi, bits) + Fr(1, 2 ** bits))
        return (a, b)
    X, Y = reg(w['lo'][0], w['hi'][0]), reg(w['lo'][1], w['hi'][1])
    tb4 = [gX(B, i), gY(B, i), gX(B, j), gY(B, j)]
    l2 = iv(tb4, eL2)
    if not l2[0] > 0:
        raise Fail('tip l2')
    mh = dy_up(math.sqrt(max(0.0, float(THq / l2[0]) - 0.25)), bits) + Fr(1, 2 ** bits)
    while not posB(tb4, SUB(MUL(eL2, C(Fr(1, 4) + mh ** 2)), C(THq))):
        mh = dy_up(mh * Fr(1000001, 1000000), bits)
    v = float(RLq / l2[1]) - 0.25
    ml = Z if v <= 0 else dy_down(math.sqrt(v), bits) - Fr(1, 2 ** bits)
    while ml > 0 and not iv(tb4, MUL(eL2, C(Fr(1, 4) + ml ** 2)))[1] <= RLq:
        ml = dy_down(ml * Fr(999999, 1000000), bits)
    if ml < 0:
        ml = Z
    tb5 = tb4 + [(ml, mh)]
    Lx, Ly = eLx(s), eLy(s)
    cost = 2
    tin = []
    for g in (Lx, SUB(C(1), Lx), Ly, SUB(C(1), Ly)):
        t, n = build_tree(goalEs(g), tb5)
        tin.append(t)
        cost += n
    treg = []
    for skip, g in ((X[0] <= 0, SUB(Lx, C(X[0]))), (1 <= X[1], SUB(C(X[1]), Lx)),
                    (Y[0] <= 0, SUB(Ly, C(Y[0]))), (1 <= Y[1], SUB(C(Y[1]), Ly))):
        if skip:
            treg.append('L')
        else:
            t, n = build_tree(goalEs(g), tb5)
            treg.append(t)
            cost += n
    tsep = []
    for m in range(12):
        if m in (i, j) or m in alts:
            continue
        try:
            t, n = build_tree(sepEs(s), tb5 + [gX(B, m), gY(B, m)])
        except Fail:   # also split the separated centre (chkT may bisect any box variable)
            t, n = build_tree(sepEs(s), tb5 + [gX(B, m), gY(B, m)], nsplit=7)
        tsep.append((m, t))
        cost += n
    data = ('tip', i, j, sgb, qm, alts, X, Y, ml, mh, tin, treg, tsep)
    return data, mkFact(X, Y, [i, j], alts), cost


# ------------------------------------------------------------------------------------------------ duals
def dual_check(Bfull, x0, cs):
    """Mirror of dualOK (leaf/parts/L1_dual.lean); cs = [(k, q, mu)].  Returns the margin or None."""
    n = len(Bfull)
    coef = {}
    K = Z
    smu = Z
    for k, q, mu in cs:
        px = 24 + 2 * q
        if mu < 0 or not px + 1 < n or not 2 * k + 1 < n:
            return None
        a0 = x0[px] - x0[2 * k]
        b0 = x0[px + 1] - x0[2 * k + 1]
        for v, g in ((px, 2 * mu * a0), (2 * k, -(2 * mu * a0)), (px + 1, 2 * mu * b0), (2 * k + 1, -(2 * mu * b0))):
            coef[v] = coef.get(v, Z) + g
        K += mu * (a0 ** 2 + b0 ** 2)
        smu += mu
    lm = Z
    for v in range(n):
        g = coef.get(v, Z)
        if g != 0:
            lm += min(g * Bfull[v][0], g * Bfull[v][1])
    return lm - K - smu * THq


def make_dual(B, F, fmap, cert, xbits=24, mbits=30):
    # S0013: retry with finer dyadic roundings of the dual point and multipliers before giving up
    for xb, mb in ((xbits, mbits), (40, 50), (53, 64)):
        try:
            return make_dual1(B, F, fmap, cert, xb, mb)
        except Fail:
            pass
    raise Fail('dual margin')


def make_dual1(B, F, fmap, cert, xbits, mbits):
    Bfull = list(B)
    for f in F:
        Bfull += [f.X, f.Y]
    x0 = [(lo + hi) / 2 for lo, hi in Bfull]
    for v in range(24):
        x0[v] = dy_down(cert['x'][v], xbits)
    for w2, wq in enumerate(cert['wi']):
        q = fmap[wq]
        x0[24 + 2 * q] = dy_down(cert['x'][24 + 2 * w2], xbits)
        x0[25 + 2 * q] = dy_down(cert['x'][25 + 2 * w2], xbits)
    raw = []
    for k, w, mu in cert['cc']:
        q = (-1 - w) if w < 0 else fmap[cert['wi'][w]]
        if k not in F[q].cs:
            raise Fail('dual contact')
        raw.append((k, q, mu))
    mx = max(mu for _, _, mu in raw)
    for tau in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5, 1e-6, 0.0):
        cs = [(k, q, dy_down(mu / mx, mbits)) for k, q, mu in raw if mu >= tau * mx and mu > 0]
        cs = [c for c in cs if c[2] > 0]
        mg = dual_check(Bfull, x0, cs)
        if mg is not None and mg > 0:
            return x0, cs, float(mg)
    raise Fail('dual margin')


# ------------------------------------------------------------------------------------------ leaf export
def export_leaf(L):
    B = L['box']
    W = L['W']
    F = anc_facts()
    fmap = {}
    steps = []
    stats = {'fix': 0, 'seg': 0, 'side': 0, 'tip': 0, 'prim_fix': 0, 'prim_seg': 0, 'prim_side': 0, 'prim_tip': 0}
    maxlev = max((len(c['ch']) for c in L['certs']), default=0)
    need = set(q for q, w in enumerate(W) if w['used'] and not w['ban'])
    need |= set(q for q, w in enumerate(W) if 0 <= w['drank'] < maxlev and not w['ban'])
    for c in L['certs']:
        need |= set(c['wi'])
    stack = list(need)
    while stack:
        q = stack.pop()
        d = W[q]['dep']
        if d >= 0 and d not in need:
            need.add(d)
            stack.append(d)
    segf = {}
    for q in sorted(need):
        w = W[q]
        if w['kind'] == 2:
            st, f, cost = step_fix(B, w)
            kind = 'fix'
        elif w['kind'] == 0:
            qf = w['own'][0] if w['dep'] < 0 else fmap[w['dep']]
            if w['dep'] < 0 and w['own'][0] >= 10:
                raise Fail('side start anchor')
            st, f, cost = step_side(B, F, w, qf)
            kind = 'side'
        else:
            if w['dep'] == -2:
                key = (w['ti'], w['tj'])
                if key not in segf:
                    sst, sf, scost = step_seg(B, *key)
                    steps.append(sst)
                    F.append(sf)
                    segf[key] = len(F) - 1
                    stats['seg'] += 1
                    stats['prim_seg'] += scost
                qm = segf[key]
            else:
                qm = fmap[w['dep']]
            st, f, cost = step_tip(B, F, w, qm)
            kind = 'tip'
        steps.append(st)
        F.append(f)
        fmap[q] = len(F) - 1
        stats[kind] += 1
        stats['prim_' + kind] += cost
    certs = {tuple(c['ch']): c for c in L['certs']}
    dstats = {'duals': 0, 'contacts': 0, 'splits': 0, 'margin_min': 1.0}

    def build(prefix, F, fmap):
        if prefix in certs:
            x0, cs, mg = make_dual(B, F, fmap, certs[prefix])
            dstats['duals'] += 1
            dstats['contacts'] += len(cs)
            dstats['margin_min'] = min(dstats['margin_min'], mg)
            return ('dual', x0, cs)
        lev = len(prefix)
        wq = [q for q, w in enumerate(W) if w['drank'] == lev and not w['ban']]
        if len(wq) != 1:
            raise Fail('no disjunction at level %d' % lev)
        wq = wq[0]
        alts = W[wq]['alt'][:W[wq]['nalt']]
        if len(alts) < 2:
            return build(prefix + (0,), F, fmap)

        def chain(fidx, idx, F):
            a = idx[0]
            f = F[fidx]
            F1 = F + [Fact(f.X, f.Y, f.cs + [alts[a]], [])]
            m1 = dict(fmap)
            m1[wq] = len(F)
            c1 = build(prefix + (a,), F1, m1)
            rest = idx[1:]
            F2 = F + [mkFact(f.X, f.Y, f.cs, [alts[b] for b in rest])]
            dstats['splits'] += 1
            if len(rest) == 1:
                m2 = dict(fmap)
                m2[wq] = len(F)
                c2 = build(prefix + (rest[0],), F2, m2)
            else:
                c2 = chain(len(F), rest, F2)
            return ('split', fidx, c1, c2)
        return chain(fmap[wq], list(range(len(alts))), F)

    tree = build((), F, fmap)
    stats.update(dstats)
    stats['facts'] = len(F)
    stats['prim'] = stats['prim_fix'] + stats['prim_seg'] + stats['prim_side'] + stats['prim_tip'] + \
        dstats['contacts'] + dstats['duals']
    return B, steps, tree, stats


# ------------------------------------------------------------------------------------------- Lean output
def lq(x):
    x = Fr(x)
    if x.denominator == 1:
        return '(%d : ℚ)' % x.numerator
    return '((%d : ℚ) / %d)' % (x.numerator, x.denominator)


def lpair(p):
    return '(%s, %s)' % (lq(p[0]), lq(p[1]))


def ltree(t):
    if t == 'L':
        return 'Lf'
    return '(Nd %d %s %s)' % (t[1], ltree(t[2]), ltree(t[3]))


def lb(b):
    return 'true' if b else 'false'


def lstep(st):
    k = st[0]
    if k == 'fix':
        return 'Step.fix %s %s %d' % (lq(st[1]), lq(st[2]), st[3])
    if k == 'seg':
        return 'Step.seg %d %d [%s]' % (st[1], st[2], ', '.join(lq(t) for t in st[3]))
    if k == 'side':
        _, T, kk, cm, qf, x0, x1, ps = st
        pss = ', '.join('(%s, %s, %s)' % (lq(a), lq(b), lq(c)) for a, b, c in ps)
        return 'Step.side ⟨⟨%s, %s, %s⟩, %d, %d, %d, %s, %s, [%s]⟩' % (lb(T[0]), lb(T[1]), lb(T[2]), kk, cm, qf,
                                                                  lq(x0), lq(x1), pss)
    _, i, j, sgb, qm, alts, X, Y, ml, mh, tin, treg, tsep = st
    seps = ', '.join('(%d, %s)' % (m, ltree(t)) for m, t in tsep)
    return 'Step.tip ⟨%d, %d, %s, %d, [%s], %s, %s, %s, %s, %s, [%s]⟩' % (
        i, j, lb(sgb), qm, ', '.join(str(a) for a in alts), lpair(X), lpair(Y), lq(ml), lq(mh),
        ', '.join(ltree(t) for t in tin + treg), seps)


def lcert(c):
    if c[0] == 'dual':
        return 'Cert.dual [%s] [%s]' % (', '.join(lq(x) for x in c[1]),
                                         ', '.join('⟨%d, %d, %s⟩' % (k, q, lq(mu)) for k, q, mu in c[2]))
    return 'Cert.split %d (%s) (%s)' % (c[1], lcert(c[2]), lcert(c[3]))


def lleaf(name, B, steps, tree):
    body = lcert(tree)
    for st in reversed(steps):
        body = 'Cert.step (%s) (%s)' % (lstep(st), body)
    return ('def %sB : List (ℚ × ℚ) := [%s]\n\ndef %sC : Cert :=\n  %s\n\n' % (
        name, ', '.join(lpair(p) for p in B), name, body))


def main():
    a = sys.argv[1:]
    dump, out = a[0], a[1]
    pick = None
    core = None
    statsf = None
    prefix = 'L'
    header = True
    profile = False
    i = 2
    while i < len(a):
        if a[i] == '--leaves':
            pick = [int(x) for x in a[i + 1].split(',')]
        elif a[i] == '--core':
            core = a[i + 1]
        elif a[i] == '--stats':
            statsf = a[i + 1]
        elif a[i] == '--prefix':
            prefix = a[i + 1]
        elif a[i] == '--noheader':
            header = False
            i -= 1
        elif a[i] == '--profile':
            profile = True
            i -= 1
        i += 2
    leaves = parse(dump)
    idx = pick if pick is not None else list(range(len(leaves)))
    parts, allstats = [], []
    for n in idx:
        t0 = time.time()
        try:
            B, steps, tree, st = export_leaf(leaves[n])
        except Fail as e:
            print('leaf %d: FAIL %s' % (n, e))
            allstats.append({'leaf': n, 'fail': str(e)})
            continue
        st['leaf'] = n
        st['export_s'] = round(time.time() - t0, 2)
        allstats.append(st)
        print('leaf %d: ok %s' % (n, json.dumps(st)))
        parts.append((n, lleaf('%s%d' % (prefix, n), B, steps, tree)))
    with open(out, 'w') as f:
        if core:
            f.write(open(core).read())
        f.write('\n/-! S0012 test leaves (generated by discovery/s12_export.py from an engine dump). -/\n\n')
        f.write('namespace P12\n\n')
        if header:
            f.write('abbrev Lf : STree := STree.leaf\nabbrev Nd : ℕ → STree → STree → STree := STree.node\n\n')
        for n, txt in parts:
            f.write(txt)
        for n, _ in parts:
            nm = '%s%d' % (prefix, n)
            f.write('set_option maxRecDepth 100000 in\n%stheorem %s_ok : chkLeaf %sB %sC = true := by decide +kernel\n\n'
                    % ('set_option profiler true in\n' if profile else '', nm, nm, nm))
        f.write('end P12\n')
    if statsf:
        json.dump(allstats, open(statsf, 'w'), indent=1)


if __name__ == '__main__':
    main()
