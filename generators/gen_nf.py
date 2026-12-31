"""Generate parts/H_nf.lean (p = 12): the near-field theorem NF on the product box N(h) (own code, 2026-12-11).

Adapted from Research/ExactOptimalityP11/generators/gen_nf.py (own earlier code).  Twelve centers G (arbitrary, each
coordinate within h of the dyadic candidate center; the box is symmetric under the central inversion
G ↦ sigG G = invP ∘ G ∘ (· + 6)).  The nine weighted representative witnesses W1 … W9 (W0 carries zero weight) are
realized as tie points of G (side points of bisectors, circumcenters, the corner (0,1)) that lie in Q and whose owners
are nearest among all twelve centers.  Each sign condition is certified by the kernel interval evaluator applied to its
exact Taylor expansion around the box center (identity with the geometric expression by `ring`).  The inverted
witnesses are the representative ones of sigG G.  Covering then gives every weighted contact <= r^2 and S1 gives
t* <= r^2.

usage: gen_nf.py [OUT] [--inv N]   (box half-width h = 1/N, default 128); --dry: only report the Taylor margins.
"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy as sp
import mpmath as mp
mp.mp.dps = 60
args = [a for a in sys.argv[1:]]
DRY = '--dry' in args
INV = 128
if '--inv' in args: INV = int(args[args.index('--inv') + 1])
pos = [a for i, a in enumerate(args) if not a.startswith('--') and (i == 0 or args[i - 1] != '--inv')]
OUT = pos[0] if pos else os.path.join(HERE, '..', 'parts', 'H_nf.lean')
HD = os.path.join(HERE, '..', 'handoff', 'data')
cand = json.load(open(os.path.join(HD, 'candidate.json')))
ROOT = [mp.mpf(s) for s in cand['root_vector']]
NC = 12
H = sp.Rational(1, INV)
SC = 2 ** 30
CK = [None] * 24
for i in range(6):
    for j in range(2):
        c = sp.Rational(int(mp.nint(ROOT[2 * i + j] * SC)), SC)
        CK[2 * i + j] = c
        CK[2 * (i + 6) + j] = 1 - c
X = sp.symbols('x0:24')
P = [(X[2 * i], X[2 * i + 1]) for i in range(NC)]
SUB0 = {X[k]: CK[k] for k in range(24)}
CONT = [(c['witness'], c['center']) for c in cand['contacts']]
# weighted representative witnesses: owners in contact order; kind
OWN = {}
for (k, l) in CONT:
    if k == 0: continue
    OWN.setdefault(k, []).append(l)
REPS = cand['representatives']
def kind(k):
    fa = REPS[k]['free_axes']
    pt = [sp.Rational(x) for x in REPS[k]['point']]
    if len(fa) == 0: return ('corner', (int(pt[0]), int(pt[1])))
    if len(fa) == 2: return ('triple', None)
    if fa == [1]: return ('sideX', int(pt[0]))     # x fixed, y free
    return ('sideY', int(pt[1]))                     # y fixed, x free
USE = sorted(OWN)
assert USE == list(range(1, 10))
FREE = []
for k, r in enumerate(REPS):
    for j in r['free_axes']: FREE.append((k, j))

def lq(r):
    r = sp.Rational(r)
    return '(%d : ℚ)' % r.p if r.q == 1 else '((%d : ℚ) / %d)' % (r.p, r.q)
def gname(i): return '(G %d)' % i

def geom(k):
    """sympy (D, Nx, Ny) and Lean texts (D, Nx, Ny, W) for witness k (two or three owners)"""
    kd, fx = kind(k)
    own = OWN[k]
    if kd == 'sideX':
        p, q = own; (px, py), (qx, qy) = P[p], P[q]
        D = 2 * (qy - py); Ny = ((qx - fx) ** 2 + qy ** 2) - ((px - fx) ** 2 + py ** 2); Nx = fx * D
        dl = 'eDx %s %s' % (gname(p), gname(q)); nyl = 'eNx %s %s %d' % (gname(p), gname(q), fx)
        return D, Nx, Ny, (dl, '%d * %s' % (fx, dl), nyl, 'sideX %s %s %d' % (gname(p), gname(q), fx))
    if kd == 'sideY':
        p, q = own; (px, py), (qx, qy) = P[p], P[q]
        D = 2 * (qx - px); Nx = ((qy - fx) ** 2 + qx ** 2) - ((py - fx) ** 2 + px ** 2); Ny = fx * D
        dl = 'eDy %s %s' % (gname(p), gname(q)); nxl = 'eNy %s %s %d' % (gname(p), gname(q), fx)
        return D, Nx, Ny, (dl, nxl, '%d * %s' % (fx, dl), 'sideY %s %s %d' % (gname(p), gname(q), fx))
    p, q, r = own; (px, py), (qx, qy), (rx, ry) = P[p], P[q], P[r]
    Aq = (qx ** 2 + qy ** 2) - (px ** 2 + py ** 2); Ar = (rx ** 2 + ry ** 2) - (px ** 2 + py ** 2)
    D = 2 * ((qx - px) * (ry - py) - (qy - py) * (rx - px)); Nx = Aq * (ry - py) - Ar * (qy - py); Ny = (qx - px) * Ar - (rx - px) * Aq
    a3 = '%s %s %s' % (gname(p), gname(q), gname(r))
    return D, Nx, Ny, ('cD ' + a3, 'cNx ' + a3, 'cNy ' + a3, 'circ ' + a3)

D_ = sp.symbols('d0:24')
MARGINS = []
def centered(expr):
    e = sp.expand(expr.subs({X[k]: CK[k] + D_[k] for k in range(24)}))
    Pd = sp.Poly(e, *D_)
    terms = Pd.terms()
    c0 = Pd.coeff_monomial(1)
    lb = c0 - sum(abs(c) * H ** sum(m) for m, c in terms if sum(m) > 0)
    return Pd, terms, c0, lb

def pe_text(terms):
    parts = []
    for mon, co in terms:
        fac = []
        for k, ex in enumerate(mon):
            if ex == 0: continue
            dk = '(.sub (.var %d) (.cst %s))' % (k, lq(CK[k]))
            if ex == 1: fac.append(dk)
            elif ex == 2: fac.append('(.sq %s)' % dk)
            else:
                t = '(.sq %s)' % dk
                for _ in range(ex - 2): t = '(.mul %s %s)' % (t, dk)
                fac.append(t)
        if not fac: parts.append('(.cst %s)' % lq(co)); continue
        t = fac[0]
        for f in fac[1:]: t = '(.mul %s %s)' % (t, f)
        parts.append('(.mul (.cst %s) %s)' % (lq(co), t))
    while len(parts) > 1:
        nxt = [('(.add %s %s)' % (parts[i], parts[i + 1])) for i in range(0, len(parts) - 1, 2)]
        if len(parts) % 2: nxt.append(parts[-1])
        parts = nxt
    return parts[0]

L = []
w = L.append
nconds = [0]
def cond_lemma(name, stmt, expr, defs):
    Pd, terms, c0, lb = centered(expr)
    MARGINS.append((float(lb), float(c0), name))
    if DRY: return
    assert lb > 0, ('Taylor bound fails', name, float(lb), float(c0))
    simps = ', '.join(['PE.ev', 'envG'] + defs)
    w('set_option linter.unusedSimpArgs false in\nlemma %s (G : Fin 12 → Pt) (hG : G ∈ NB) : %s :=\n'
      '  gpos %s _ G hG (by simp [%s]; ring) (by decide +kernel)' % (name, stmt, pe_text(terms), simps))
    nconds[0] += 1

w('/-!\n# Near-field theorem on the product box `N(HWTXT)`\n\n'
  '`NB` is the set of center tuples whose 24 coordinates lie within `HWTXT` of the dyadic candidate centers\n'
  '(multiples of `2^-30`, symmetric under the central inversion).  On `NB` the nine weighted representative witnesses\n'
  'are realized by tie points of `G` (side points of bisectors, circumcenters, the corner `(0,1)`) that lie in `Q` and\n'
  'whose owners are nearest among all twelve centers: NCONDTXT polynomial sign conditions, each certified by kernel\n'
  'interval evaluation of its exact Taylor expansion around the box center.  The inverted witnesses are the\n'
  'representative ones of `sigG G` (`NB_sig`, `cover_sig`).  Covering then bounds every weighted contact by `r ^ 2`, and\n'
  '`S1` gives `t* ≤ r ^ 2` (theorem `NF`).  Generated by `generators/gen_nf.py` (adapted from the p = 11 generator).\n-/\n\n'
  'namespace P12\n')
w('''/-! ## Tie points (copied from `Research/ExactOptimalityP11/parts/G_nf.lean`, own earlier code) -/

def eDx (p q : Pt) : ℝ := 2 * (q.2 - p.2)
def eNx (p q : Pt) (X : ℝ) : ℝ := ((q.1 - X) ^ 2 + q.2 ^ 2) - ((p.1 - X) ^ 2 + p.2 ^ 2)
/-- Point of the side `x = X` equidistant from `p` and `q`. -/
noncomputable def sideX (p q : Pt) (X : ℝ) : Pt := (X, eNx p q X * (eDx p q)⁻¹)
def eDy (p q : Pt) : ℝ := 2 * (q.1 - p.1)
def eNy (p q : Pt) (Y : ℝ) : ℝ := ((q.2 - Y) ^ 2 + q.1 ^ 2) - ((p.2 - Y) ^ 2 + p.1 ^ 2)
/-- Point of the side `y = Y` equidistant from `p` and `q`. -/
noncomputable def sideY (p q : Pt) (Y : ℝ) : Pt := (eNy p q Y * (eDy p q)⁻¹, Y)

lemma sideX_2 (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : (sideX p q X).2 * eDx p q = eNx p q X := by
  simp only [sideX]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideY_1 (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : (sideY p q Y).1 * eDy p q = eNy p q Y := by
  simp only [sideY]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma sideX_eq (p q : Pt) (X : ℝ) (h : eDx p q ≠ 0) : sqd (sideX p q X) p = sqd (sideX p q X) q := by
  have h2 := sideX_2 p q X h
  have e1 : (sideX p q X).1 = X := rfl
  unfold sqd; rw [e1]; unfold eDx eNx at h2
  linear_combination h2

lemma sideY_eq (p q : Pt) (Y : ℝ) (h : eDy p q ≠ 0) : sqd (sideY p q Y) p = sqd (sideY p q Y) q := by
  have h1 := sideY_1 p q Y h
  have e2 : (sideY p q Y).2 = Y := rfl
  unfold sqd; rw [e2]; unfold eDy eNy at h1
  linear_combination h1

lemma circ_1 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).1 * cD p q r = cNx p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma circ_2 (p q r : Pt) (h : cD p q r ≠ 0) : (circ p q r).2 * cD p q r = cNy p q r := by
  simp only [circ]; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

lemma orient_ne (p q r : Pt) (h : cD p q r ≠ 0) : orient p q r ≠ 0 := by
  intro h0; apply h; unfold cD; unfold orient at h0; linarith

def phiL (D Nx Ny : ℝ) (p l : Pt) : ℝ :=
  D * ((l.1 ^ 2 + l.2 ^ 2) - (p.1 ^ 2 + p.2 ^ 2)) - 2 * (Nx * (l.1 - p.1) + Ny * (l.2 - p.2))

lemma far_of (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny) :
    D * (sqd w l - sqd w p) = phiL D Nx Ny p l := by
  unfold sqd phiL
  linear_combination (-2 * (l.1 - p.1)) * h1 + (-2 * (l.2 - p.2)) * h2

lemma le_of_phi (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < D) (hP : 0 < phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma le_of_phi' (w p l : Pt) (D Nx Ny : ℝ) (h1 : w.1 * D = Nx) (h2 : w.2 * D = Ny)
    (hD : 0 < -D) (hP : 0 < -phiL D Nx Ny p l) : sqd w p ≤ sqd w l := by
  have e := far_of w p l D Nx Ny h1 h2
  rw [← e] at hP
  nlinarith

lemma inQ_of (v D N : ℝ) (hv : v * D = N) (hD : 0 < D) (h0 : 0 < N) (h1 : 0 < D - N) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma inQ_of' (v D N : ℝ) (hv : v * D = N) (hD : 0 < -D) (h0 : 0 < -N) (h1 : 0 < -(D - N)) :
    0 ≤ v ∧ v ≤ 1 := by
  constructor <;> nlinarith

lemma owner_le {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (w : Pt) (hw : w ∈ Q) (o : Fin 12)
    (hmin : ∀ k, sqd w (G o) ≤ sqd w (G k)) : sqd w (G o) ≤ r ^ 2 := by
  obtain ⟨k, hk⟩ := hc.2 w hw
  exact (hmin k).trans hk

lemma le_of_sub_pos {a b : ℝ} (h : 0 < b - a) : a ≤ b := by linarith

/-! ## The near-field box and its inversion symmetry -/
''')
w('/-- Coordinates of a center tuple as an environment for the interval evaluator. -/')
w('noncomputable def envG (G : Fin 12 → Pt) : ℕ → ℝ := fun n =>\n  [%s].getD n 0' % ', '.join(
    '(G %d).%d' % (k // 2, k % 2 + 1) for k in range(24)))
w('/-- The box `N(HWTXT)` around the dyadic candidate centers. -/')
w('def BBN : List (ℚ × ℚ) := [%s]' % ', '.join('(%s, %s)' % (lq(CK[k] - H), lq(CK[k] + H)) for k in range(24)))
w('/-- Center tuples in the near-field box. -/')
w('def NB : Set (Fin 12 → Pt) := {G | InB BBN (envG G)}')
w('lemma gpos (e : PE) (r : ℝ) (G : Fin 12 → Pt) (hG : G ∈ NB) (hr : e.ev (envG G) = r) (hc : e.posB BBN = true) : 0 < r :=\n'
  '  hr ▸ PE.posB_sound BBN _ hG e hc')
w('''/-- The inverted tuple: center `i` of `sigG G` is the inversion of center `i + 6` of `G`. -/
def sigG (G : Fin 12 → Pt) : Fin 12 → Pt := fun i => invP (G (i + 6))

lemma sig_sqd (a : Pt) (G : Fin 12 → Pt) (l : Fin 12) : sqd (invP a) (G (l + 6)) = sqd a (sigG G l) := by
  simp only [sigG, sqd, invP]; ring

lemma cover_sig (G : Fin 12 → Pt) (r : ℝ) (hc : Cover Q G r) : Cover Q (sigG G) r := by
  refine ⟨hc.1, fun v hv => ?_⟩
  obtain ⟨k, hk⟩ := hc.2 (invP v) (inQ_inv v hv)
  refine ⟨k + 6, ?_⟩
  have e : sigG G (k + 6) = invP (G k) := by
    simp only [sigG]
    congr 2
    rw [add_assoc]
    exact add_eq_left.mpr rfl
  rw [e]
  have : sqd v (invP (G k)) = sqd (invP v) (G k) := by simp only [sqd, invP]; ring
  rw [this]; exact hk
''')
# NB_sig
w('lemma NB_sig (G : Fin 12 → Pt) (hG : G ∈ NB) : sigG G ∈ NB := by')
w('  intro n')
w('  rcases Nat.lt_or_ge n 24 with hn | hn')
w('  · interval_cases n')
for n in range(24):
    i, j = n // 2, n % 2
    n2 = 2 * ((i + 6) % 12) + j
    w('    · have h := hG %d\n      simp [BBN, envG, sigG, invP] at h ⊢\n      constructor <;> linarith [h.1, h.2]' % n2)
w('  · have e1 : envG (sigG G) n = 0 := by\n      simp only [envG]; rw [List.getD_eq_default]; simp; omega')
w('    have e2 : BBN.getD n (0, 0) = (0, 0) := by\n      rw [List.getD_eq_default]; simp [BBN]; omega')
w('    rw [e1, e2]; simp')

# conditions
vert_info = {}
for k in USE:
    kd, fx = kind(k)
    own = OWN[k]
    if kd == 'corner':
        o = own[0]; cx, cy = fx
        for l in range(NC):
            if l == o: continue
            expr = (P[l][0] - cx) ** 2 + (P[l][1] - cy) ** 2 - (P[o][0] - cx) ** 2 - (P[o][1] - cy) ** 2
            cond_lemma('nc%d_%d' % (k, l), '0 < sqd (%d, %d) (G %d) - sqd (%d, %d) (G %d)' % (cx, cy, l, cx, cy, o), expr, ['sqd'])
        continue
    D, Nx, Ny, (dl, nxl, nyl, wl) = geom(k)
    s = 1 if D.subs(SUB0) > 0 else -1
    vert_info[k] = s
    neg = (lambda t: t) if s == 1 else (lambda t: '-(%s)' % t)
    defs = ['cD', 'cNx', 'cNy', 'cA'] if kd == 'triple' else (['eDx', 'eNx'] if kd == 'sideX' else ['eDy', 'eNy'])
    cond_lemma('nD%d' % k, '0 < %s' % neg(dl), s * D, defs)
    comps = [0, 1] if kd == 'triple' else ([1] if kd == 'sideX' else [0])
    for c in comps:
        Nc, ncl = (Nx, nxl) if c == 0 else (Ny, nyl)
        cond_lemma('nQ%d_%d_0' % (k, c), '0 < %s' % neg(ncl), s * Nc, defs)
        cond_lemma('nQ%d_%d_1' % (k, c), '0 < %s' % neg('%s - %s' % (dl, ncl)), s * (D - Nc), defs)
    o = own[0]
    for l in range(NC):
        if l in own: continue
        phi = D * ((P[l][0] ** 2 + P[l][1] ** 2) - (P[o][0] ** 2 + P[o][1] ** 2)) - 2 * (Nx * (P[l][0] - P[o][0]) + Ny * (P[l][1] - P[o][1]))
        cond_lemma('nL%d_%d' % (k, l), '0 < %s' % neg('phiL (%s) (%s) (%s) (G %d) (G %d)' % (dl, nxl, nyl, o, l)), s * phi,
                   defs + ['phiL'])
if DRY:
    MARGINS.sort()
    print('h = 1/%d: worst Taylor lower bounds' % INV)
    for m in MARGINS[:8]: print('  %-10s lb %.3e  value %.3e' % (m[2], m[0], m[1]))
    print('conditions', len(MARGINS), 'failing', sum(1 for m in MARGINS if m[0] <= 0))
    sys.exit(0)

# free coordinates of the tie points
UL = []
for f, (k, j) in enumerate(FREE):
    if k == 0: raise SystemExit('witness 0 has no free coordinate')
    UL.append('(%s).%d' % (geom(k)[3][3], j + 1))
w('/-- Free coordinates of the tie points of `G` (witness order of `wq`). -/')
w('noncomputable def uN (G : Fin 12 → Pt) : Fin 11 → ℝ :=\n  ![%s]' % ', '.join(UL))
# per-witness owner bounds
for k in USE:
    kd, fx = kind(k)
    own = OWN[k]; o = own[0]
    concl = ' ∧ '.join('sqd (wq (uN G) %d) (G %d) ≤ r ^ 2' % (k, i) for i in own)
    w('lemma nv%d (G : Fin 12 → Pt) (hG : G ∈ NB) (r : ℝ) (hc : Cover Q G r) :\n    %s := by' % (k, concl))
    if kd == 'corner':
        cx, cy = fx
        w('  have hw : wq (uN G) %d = (%d, %d) := rfl' % (k, cx, cy))
        w('  rw [hw]')
        w('  have hQ : ((%d, %d) : Pt) ∈ Q := by simp [Q]' % (cx, cy))
        w('  refine owner_le hc _ hQ %d ?_' % o)
        w('  intro l; fin_cases l')
        for l in range(NC):
            if l == o: w('  · exact le_refl _')
            else: w('  · exact le_of_sub_pos (nc%d_%d G hG)' % (k, l))
        continue
    s = vert_info[k]
    D, Nx, Ny, (dl, nxl, nyl, wl) = geom(k)
    w('  have hw : wq (uN G) %d = %s := rfl' % (k, wl))
    w('  rw [hw]')
    w('  have hD := nD%d G hG' % k)
    w('  have hD0 : %s ≠ 0 := by intro h0; rw [h0] at hD; norm_num at hD' % dl)
    PRIME = '' if s == 1 else "'"
    if kd == 'triple':
        a3 = '(G %d) (G %d) (G %d)' % tuple(own)
        w('  have h1 := circ_1 %s hD0' % a3)
        w('  have h2 := circ_2 %s hD0' % a3)
        w('  have eq_q := circ_eq_q %s (orient_ne %s hD0)' % (a3, a3))
        w('  have eq_r := circ_eq_r %s (orient_ne %s hD0)' % (a3, a3))
        w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, k, k))
        w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, k, k))
        w('  have hQ : %s ∈ Q := ⟨a.1, a.2, b.1, b.2⟩' % wl)
        eqs = {own[1]: 'eq_q', own[2]: 'eq_r'}
    else:
        p, q = own
        if kd == 'sideX':
            w('  have h2 := sideX_2 (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have h1 : (%s).1 * %s = %d * %s := rfl' % (wl, dl, fx, dl))
            w('  have eq_q := sideX_eq (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have b := inQ_of%s _ _ _ h2 hD (nQ%d_1_0 G hG) (nQ%d_1_1 G hG)' % (PRIME, k, k))
            w('  have hQ : %s ∈ Q := ⟨by simp [sideX], by simp [sideX], b.1, b.2⟩' % wl)
        else:
            w('  have h1 := sideY_1 (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have h2 : (%s).2 * %s = %d * %s := rfl' % (wl, dl, fx, dl))
            w('  have eq_q := sideY_eq (G %d) (G %d) %d hD0' % (p, q, fx))
            w('  have a := inQ_of%s _ _ _ h1 hD (nQ%d_0_0 G hG) (nQ%d_0_1 G hG)' % (PRIME, k, k))
            w('  have hQ : %s ∈ Q := ⟨a.1, a.2, by simp [sideY], by simp [sideY]⟩' % wl)
        eqs = {q: 'eq_q'}
    w('  have hmin : ∀ l, sqd (%s) (G %d) ≤ sqd (%s) (G l) := by' % (wl, o, wl))
    w('    intro l; fin_cases l')
    for l in range(NC):
        if l == o: w('    · exact le_refl _')
        elif l in own: w('    · exact le_of_eq %s' % eqs[l])
        else: w('    · exact le_of_phi%s _ _ _ _ _ _ h1 h2 hD (nL%d_%d G hG)' % (PRIME, k, l))
    w('  have h3 := owner_le hc _ hQ %d hmin' % o)
    parts = ['h3'] + ['(by rw [← %s]; exact h3)' % eqs[i] for i in own[1:]]
    w('  exact ⟨%s⟩' % ', '.join(parts))

def acc(v, k, l):
    own = OWN[k]; i = own.index(l); n = len(own)
    if n == 1: return v
    return v + ('.2' * i) + ('.1' if i < n - 1 else '')
w('/-- **Near-field theorem.**  Every covering of `Q` by centers in the near-field box has `t* ≤ r ^ 2`. -/')
w('theorem NF (G : Fin 12 → Pt) (hG : G ∈ NB) (r : ℝ) (hc : Cover Q G r) : rt ≤ r ^ 2 := by')
w('  have hG\' := NB_sig G hG')
w('  have hc\' := cover_sig G r hc')
for k in USE:
    w('  have v%d := nv%d G hG r hc' % (k, k))
    w("  have w%d := nv%d (sigG G) hG' r hc'" % (k, k))
w("  refine S1 G (uN G) (uN (sigG G)) (r ^ 2) ?_ ?_")
w('  · intro e he')
w('    fin_cases e')
w('    · exact absurd rfl he')
for e in range(1, 21):
    k, l = CONT[e]
    w('    · exact %s' % acc('v%d' % k, k, l))
w('  · intro e he')
w('    fin_cases e')
w('    · exact absurd rfl he')
for e in range(1, 21):
    k, l = CONT[e]
    w('    · rw [sig_sqd]; exact %s' % acc('w%d' % k, k, l))
w('\nend P12\n')
open(OUT, 'w').write('\n'.join(L).replace('HWTXT', '1/%d' % INV).replace('NCONDTXT', str(nconds[0])))
MARGINS.sort()
print('wrote', OUT, len(L), 'lines;', nconds[0], 'conditions; worst lb %.3e (%s)' % (MARGINS[0][0], MARGINS[0][2]))
