"""p = 12 candidate system (handoff docs/02), built independently from the handoff JSON *data*.

The handoff scripts are not executed.  This module reads only `handoff/data/candidate.json`
(incidence: representative witnesses, owners, free axes, contacts) and constructs the 45 equations
as exact sparse polynomials of degree <= 2 over Fractions.

Variable order (docs/02):
  z0..z11   coordinates of representative centers F0..F5 (x then y); F_{i+6} = 1 - F_i
  z12       t = R^2
  z13..z23  free witness coordinates, representative order, x before y
  z24..z44  representative contact weights, contact array order
Equations, in this order:
  0..20   sqd(F_i, W_k) - t                                  (contact (k, i))
  21..32  center i = 0..5, coordinate j = 0,1:  sum over contacts (k, l) with l = i mod 6 of
          w_e (F_l[j] - W_k[j]) sign(l), sign = +1 for l < 6, -1 otherwise
  33..43  witness k, free coordinate j: sum over contacts (k, i) of w_e (W_k[j] - F_i[j])
  44      sum w - 1
"""
import json, os
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
HANDOFF = os.path.join(HERE, '..', 'handoff', 'data')
N = 45


def load(name):
    with open(os.path.join(HANDOFF, name)) as f:
        return json.load(f)


# --- polynomials: dict monomial(tuple of sorted var indices, len <= 2) -> Fraction ---
def pconst(c):
    return {(): Fr(c)} if c != 0 else {}


def pvar(i):
    return {(i,): Fr(1)}


def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, Fr(0)) + c
        if r[m] == 0:
            del r[m]
    return r


def pscale(p, a):
    return {m: c * a for m, c in p.items() if c * a != 0}


def psub(p, q):
    return padd(p, pscale(q, -1))


def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2))
            assert len(m) <= 2, 'degree > 2'
            r[m] = r.get(m, Fr(0)) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r


def build():
    D = load('candidate.json')
    reps = D['representatives']
    E = [(c['witness'], c['center']) for c in D['contacts']]
    assert len(reps) == 10 and len(E) == 21
    # centers
    F = [[pvar(2 * i), pvar(2 * i + 1)] for i in range(6)]
    F += [[psub(pconst(1), F[i][0]), psub(pconst(1), F[i][1])] for i in range(6)]
    t = pvar(12)
    off = 13
    W = []
    for v in reps:
        q = []
        for j in range(2):
            if j in v['free_axes']:
                q.append(pvar(off)); off += 1
            else:
                val = Fr(v['point'][j])
                assert val in (0, 1), 'fixed witness coordinate must be 0 or 1'
                q.append(pconst(val))
        W.append(q)
    assert off == 24
    w = [pvar(24 + e) for e in range(21)]
    eqs = []
    for (k, i) in E:
        dx = psub(F[i][0], W[k][0]); dy = psub(F[i][1], W[k][1])
        eqs.append(psub(padd(pmul(dx, dx), pmul(dy, dy)), t))
    for i in range(6):
        for j in range(2):
            s = {}
            for e, (k, l) in enumerate(E):
                if l % 6 == i:
                    sg = 1 if l < 6 else -1
                    s = padd(s, pscale(pmul(w[e], psub(F[l][j], W[k][j])), sg))
            eqs.append(s)
    for k, v in enumerate(reps):
        for j in v['free_axes']:
            s = {}
            for e, (kk, i) in enumerate(E):
                if kk == k:
                    s = padd(s, pmul(w[e], psub(W[k][j], F[i][j])))
            eqs.append(s)
    s = pconst(-1)
    for e in range(21):
        s = padd(s, w[e])
    eqs.append(s)
    assert len(eqs) == N
    return dict(D=D, reps=reps, E=E, eqs=eqs)


def peval(p, x):
    s = Fr(0)
    for m, c in p.items():
        v = c
        for i in m:
            v *= x[i]
        s += v
    return s


def pgrad(p, x):
    """Gradient at x (exact)."""
    g = [Fr(0)] * N
    for m, c in p.items():
        if len(m) == 1:
            g[m[0]] += c
        elif len(m) == 2:
            i, j = m
            g[i] += c * x[j]
            g[j] += c * x[i]
    return g
