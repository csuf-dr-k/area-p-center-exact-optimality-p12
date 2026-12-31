"""Generate parts/F_stress.lean (p = 12): the exact equilibrium stress at the root (own code, 2026-12-11).

The weights are root coordinates `rv 24 … rv 44` (handoff system, docs/02): the 45 equations say that the
weighted contact vectors are in equilibrium at every center (both inversion copies) and along every free witness
axis, and that the weights sum to 1.  Consequence (S1): if arbitrary centers `G`, witnesses `wq u k` and inverted
witnesses `invP (wq u' k)` satisfy every weighted contact inequality `sqd ≤ s`, then `t* ≤ s`.  The proof is one
polynomial identity (`key`, checked by `linear_combination`; coefficients computed and re-verified here with sympy)
plus nonnegativity of the weights.  The corner weight `rv 24` is exactly zero (`w0_zero`).
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy as sp
from fractions import Fraction as Fr
import sysdef as S
from pex import V as Var, C

OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'parts', 'F_stress.lean')
B = S.build()
EQ = B['eqs']
REPS = B['reps']
E = B['E']
assert len(EQ) == 45 and len(E) == 21

z = sp.symbols('z0:45')
gx = sp.symbols('gx0:12'); gy = sp.symbols('gy0:12')
u = sp.symbols('u0:11'); v = sp.symbols('v0:11')
LEAN = {}
for n in range(45): LEAN[z[n]] = 'rv %d' % n
for i in range(12): LEAN[gx[i]] = '(G %d).1' % i; LEAN[gy[i]] = '(G %d).2' % i
for f in range(11): LEAN[u[f]] = 'u %d' % f; LEAN[v[f]] = "u' %d" % f

def poly_sym(p):
    return sum((sp.Rational(c.numerator, c.denominator) * sp.Mul(*[z[i] for i in m]) for m, c in p.items()), sp.Integer(0))

EQS = [sp.expand(poly_sym(p)) for p in EQ]

def lean_rat(c):
    c = sp.Rational(c)
    return '%d' % c.p if c.q == 1 else '(%d / %d)' % (c.p, c.q)

def lean_poly(expr):
    expr = sp.expand(expr)
    if expr == 0: return '0'
    gens = sorted(expr.free_symbols, key=lambda s: s.name)
    P = sp.Poly(expr, *gens)
    out = []
    for mon, c in P.terms():
        fac = []
        for g, k in zip(gens, mon):
            if k == 0: continue
            fac.append(LEAN[g] if k == 1 else '%s ^ %d' % (('(%s)' % LEAN[g]) if ' ' in LEAN[g] and not LEAN[g].startswith('(') else LEAN[g], k))
        c = sp.Rational(c)
        if not fac:
            term = lean_rat(c); sign = ''
        else:
            body = ' * '.join(fac)
            if c == 1: term = body
            elif c == -1: term = '-' + body
            else: term = '%s * %s' % (lean_rat(c), body)
        out.append(term)
    s = out[0]
    for t in out[1:]:
        s += (' - ' + t[1:]) if t.startswith('-') else (' + ' + t)
    return s

# free coordinates: (witness, axis) in representative order, x before y  (fwc of A_defs)
FREE = []
for k, r in enumerate(REPS):
    for j in r['free_axes']: FREE.append((k, j))
assert FREE == [(1, 1), (2, 1), (4, 0), (5, 0), (6, 0), (6, 1), (7, 0), (7, 1), (8, 0), (9, 0), (9, 1)]
FIDX = {kj: f for f, kj in enumerate(FREE)}
def wit(k, uu):
    """witness k with free coordinates from uu (sympy), fixed ones from the handoff (0 or 1)."""
    out = []
    for j in range(2):
        if (k, j) in FIDX: out.append(uu[FIDX[(k, j)]])
        else: out.append(sp.Integer(int(sp.Rational(REPS[k]['point'][j]))))
    return out
def wit_lean(k, uname):
    out = []
    for j in range(2):
        if (k, j) in FIDX: out.append('%s %d' % (uname, FIDX[(k, j)]))
        else: out.append('%d' % int(sp.Rational(REPS[k]['point'][j])))
    return '(%s, %s)' % tuple(out)
WS = [wit(k, z[13:24]) for k in range(10)]                # root witnesses
FS = [[z[2 * i], z[2 * i + 1]] for i in range(6)] + [[1 - z[2 * i], 1 - z[2 * i + 1]] for i in range(6)]
FSL = [['rv %d' % (2 * i), 'rv %d' % (2 * i + 1)] for i in range(6)] + \
      [['1 - rv %d' % (2 * i), '1 - rv %d' % (2 * i + 1)] for i in range(6)]
G = [[gx[i], gy[i]] for i in range(12)]
def sqd(p, q): return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2
def inv(p): return [1 - p[0], 1 - p[1]]
wts = [z[24 + e] for e in range(21)]
t = z[12]

LHS = 0; QUAD = 0; LHS0 = 0; QUAD0 = 0
Pl, Pl2 = {}, {}
for e, (k, l) in enumerate(E):
    l2 = (l + 6) % 12
    W1 = wit(k, u); W2 = inv(wit(k, v))
    P1 = [W1[j] - WS[k][j] + FS[l][j] for j in range(2)]
    P2 = [W2[j] - inv(WS[k])[j] + FS[l2][j] for j in range(2)]
    term = wts[e] * (sqd(W1, G[l]) + sqd(W2, G[l2]))
    qd = wts[e] * (sqd(P1, G[l]) + sqd(P2, G[l2]))
    if e == 0: LHS0, QUAD0 = term, qd
    else: LHS += term; QUAD += qd
    # Lean strings of the two auxiliary points
    def coordL(kk, j, uname, sgn, Fl):
        if (kk, j) in FIDX:
            f = FIDX[(kk, j)]
            d = '(%s %d - rv %d)' % (uname, f, 13 + f)
            return ('%s + (%s)' % (d, Fl)) if sgn > 0 else ('-%s + (%s)' % (d, Fl))
        return Fl
    Pl[e] = '(%s, %s)' % (coordL(k, 0, 'u', 1, FSL[l][0]), coordL(k, 1, 'u', 1, FSL[l][1]))
    Pl2[e] = '(%s, %s)' % (coordL(k, 0, "u'", -1, FSL[l2][0]), coordL(k, 1, "u'", -1, FSL[l2][1]))

# coefficients of the root equations
coef = [0] * 45
for e in range(21): coef[e] = 2 * wts[e]
for i in range(6):
    for j in range(2):
        coef[21 + 2 * i + j] = 2 * ((G[i][j] - FS[i][j]) - (G[i + 6][j] - FS[i + 6][j]))
for f in range(11): coef[33 + f] = 2 * (u[f] + v[f] - 2 * z[13 + f])
coef[44] = 2 * t
res = sp.expand(LHS - 2 * t - QUAD - sum(coef[k] * EQS[k] for k in range(45)))
Rw, rem = sp.div(res, z[24], *([z[24]]))
Rw = sp.expand(Rw); rem = sp.expand(rem)
assert rem == 0, 'residual not divisible by the corner weight'
assert sp.expand(LHS - 2 * t - QUAD - sum(coef[k] * EQS[k] for k in range(45)) - Rw * z[24]) == 0
print('key identity verified (sympy); corner-weight coefficient has', len(sp.Add.make_args(Rw)), 'terms')

L = []
w = L.append
w('/-!\n# S1: the exact equilibrium stress at the root\n\n'
  'The contact weights are root coordinates (`rv 24 … rv 44`, handoff docs/02): equations `21 … 43` say the\n'
  'weighted contact vectors are in equilibrium at every center (both inversion copies) and along every free witness\n'
  'axis, equation `44` that the weights sum to `1`.  The corner weight `rv 24` is exactly `0` (`w0_zero`: the three\n'
  'contacts of center `9` force it), the other twenty are positive (kernel interval evaluation).  Consequence `S1`:\n'
  'if arbitrary centers `G`, witnesses `wq u k` and inverted witnesses `invP (wq u\' k)` satisfy the twenty weighted\n'
  'contact inequalities `≤ s` of both copies, then `t* ≤ s`.  The proof is one polynomial identity (`key`) checked by\n'
  '`linear_combination`.  Generated by `generators/gen_stress.py` (coefficients re-verified there with sympy).\n-/\n\n'
  'namespace P12\n')
w('/-- Central inversion of the square. -/\ndef invP (p : Pt) : Pt := (1 - p.1, 1 - p.2)\n')
w('/-- Witnesses with free coordinates `u` (fixed coordinates as in the handoff). -/')
w('def wq (u : Fin 11 → ℝ) : Fin 10 → Pt := ![%s]\n' % ', '.join(wit_lean(k, 'u') for k in range(10)))
for k in range(45):
    w('lemma eqE%d : %s = 0 := by\n  have h := eqk %d (by norm_num)\n  have hP : Pr %d = pr%d := rfl\n  rw [hP] at h\n'
      '  simp only [pr%d, qev, QT.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h\n'
      '  push_cast at h\n  simp only [rv]\n  linear_combination h' % (k, lean_poly(EQS[k]), k, k, k, k))
# positivity facts
def rposvar(name, n, stmt):
    w('lemma %s : %s :=\n  rpos (.var %d) _ (by simp [PE.ev, rv]) (by decide +kernel)' % (name, stmt, n))
for e in range(1, 21): rposvar('wp%d' % e, 24 + e, '0 < rv %d' % (24 + e))
rposvar('z13_pos', 13, '0 < rv 13')
rposvar('z16_pos', 16, '0 < rv 16')
w('lemma a9_pos : 0 < 1 - rv 6 :=\n  rpos (.sub (.cst 1) (.var 6)) _ (by simp [PE.ev, rv]) (by decide +kernel)')
w('lemma b9_pos : 0 < 1 - rv 7 :=\n  rpos (.sub (.cst 1) (.var 7)) _ (by simp [PE.ev, rv]) (by decide +kernel)')
w('''
/-- The corner contact `(W0, F9)` carries zero weight, exactly: center `9 = (a, b)` touches `W0 = (0,0)`,
`W1 = (0, z13)` and `W5 = (z16, 0)`, so `z13 = 2b`, `z16 = 2a`, and its two equilibrium equations give
`w0 + w2 - w9 = 0 = w0 - w2 + w9`. -/
lemma w0_zero : rv 24 = 0 := by
  have h13 : rv 13 = 2 * (1 - rv 7) := by
    have h : rv 13 * (rv 13 - 2 * (1 - rv 7)) = 0 := by linear_combination eqE2 - eqE0
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h z13_pos.ne'
    · linarith
  have h16 : rv 16 = 2 * (1 - rv 6) := by
    have h : rv 16 * (rv 16 - 2 * (1 - rv 6)) = 0 := by linear_combination eqE9 - eqE0
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h z16_pos.ne'
    · linarith
  have hx : (1 - rv 6) * (rv 24 + rv 26 - rv 33) = 0 := by linear_combination (-1 : ℝ) * eqE27 + rv 33 * h16
  have hy : (1 - rv 7) * (rv 24 - rv 26 + rv 33) = 0 := by linear_combination (-1 : ℝ) * eqE28 + rv 26 * h13
  have hx' := (mul_eq_zero.1 hx).resolve_left a9_pos.ne'
  have hy' := (mul_eq_zero.1 hy).resolve_left b9_pos.ne'
  linarith
''')
wsum = ' + '.join('rv %d' % (24 + e) for e in range(1, 21))
w('lemma wsum : %s = 1 := by linear_combination eqE44 - w0_zero\n' % wsum)
# S1
w('/-- **S1.** Twenty weighted contacts of both inversion copies bound `t*`. -/')
w("theorem S1 (G : Fin 12 → Pt) (u u' : Fin 11 → ℝ) (s : ℝ)\n"
  '    (h : ∀ e : Fin 21, e ≠ 0 → sqd (wq u (ctc e).1) (G (ctc e).2) ≤ s)\n'
  "    (h' : ∀ e : Fin 21, e ≠ 0 → sqd (invP (wq u' (ctc e).1)) (G ((ctc e).2 + 6)) ≤ s) : rt ≤ s := by")
Tl, Ql = [], []
for e in range(1, 21):
    k, l = E[e]; l2 = (l + 6) % 12
    A = 'sqd %s (G %d)' % (wit_lean(k, 'u'), l)
    Bq = "sqd (invP %s) (G %d)" % (wit_lean(k, "u'"), l2)
    w('  have h%d : %s ≤ s := h %d (by decide)' % (e, A, e))
    w("  have h%d' : %s ≤ s := h' %d (by decide)" % (e, Bq, e))
    T = 'rv %d * (%s + %s)' % (24 + e, A, Bq)
    Qq = 'rv %d * (sqd %s (G %d) + sqd %s (G %d))' % (24 + e, Pl[e], l, Pl2[e], l2)
    w("  have t%d : %s ≤ rv %d * (s + s) := mul_le_mul_of_nonneg_left (add_le_add h%d h%d') wp%d.le" % (e, T, 24 + e, e, e, e))
    w('  have q%d : 0 ≤ %s := mul_nonneg wp%d.le (add_nonneg (sqd_nonneg _ _) (sqd_nonneg _ _))' % (e, Qq, e))
    Tl.append(T); Ql.append(Qq)
lc = ' + '.join('(%s) * eqE%d' % (lean_poly(coef[k]), k) for k in range(45)) + ' + (%s) * w0_zero' % lean_poly(Rw)
w('  have key : %s = 2 * rt + (%s) := by\n    simp only [sqd, invP, rt]\n    linear_combination %s' % (' + '.join(Tl), ' + '.join(Ql), lc))
w('  have hs : %s = 2 * s := by linear_combination (2 * s) * wsum' % ' + '.join('rv %d * (s + s)' % (24 + e) for e in range(1, 21)))
w('  linarith [%s]' % ', '.join(['t%d' % e for e in range(1, 21)] + ['q%d' % e for e in range(1, 21)] + ['key', 'hs']))
w('\nend P12\n')
open(OUT, 'w').write('\n'.join(L))
print('wrote', OUT, len(L), 'lines')
