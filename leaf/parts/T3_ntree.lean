/-!
# Far-field tree checker on scaled-integer boxes (step S0013)

The checker `runT` of `T1_tree.lean` with every box entry, point and bound a natural number `a` standing for
`a / SN`, and every check a comparison of natural numbers (`THq` enters as `TN / (TD · 2^128)`).  The kernel
evaluates natural-number arithmetic with GMP, and the boxes never carry rational normalization terms: the measured
kernel cost of the rational version was about 54 ms and 8 MB per instruction (step S0013), too much for the far
field.  Relaxation leaves (`chkLeaf`) and the acceptance box are reached through `toQB`, the rational box of a
scaled box.  Design after the p = 8 and p = 9 certificates (`Research/AttainmentP8/cert/P8Cert`,
`Research/ExactOptimalityP9/cert/P9Cert`, natural-number boxes).

Port to p = 12 by `leaf/port_t3.py` of `Research/ExactOptimalityP11/leaf/parts/T3_ntree.lean` (own code, p = 11):
scale `SN = 625 · 2^64` (the anchors `k / 10000` are integral), twelve centers, ten anchors, free labels `10`, `11`,
the K4 exclusions `ky`, `ks` in place of `d4`, a list of acceptance boxes, and the root box and main theorem of
p = 12.  No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P12

/-! ## Scaled boxes -/

/-- The scale `625 · 2^64`. -/
def SN : ℕ := 625 * 2 ^ 64
/-- Half the scale (the coordinate `1/2`). -/
def HN : ℕ := 625 * 2 ^ 63
/-- `THq · SN² · 10^10`. -/
def TN : ℕ := 409155354 * SN ^ 2
/-- `10^10`. -/
def TD : ℕ := 10000000000

/-- The rational box of a scaled box. -/
def toQB (B : List (ℕ × ℕ)) : List (ℚ × ℚ) := B.map (fun p => ((p.1 : ℚ) / SN, (p.2 : ℚ) / SN))

/-- Entry `i` of a scaled box. -/
def gN (B : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := B.getD i (0, 0)

/-- The scaled coordinate `u` lies in `I`. -/
def IN (I : ℕ × ℕ) (u : ℝ) : Prop := (I.1 : ℝ) ≤ u ∧ u ≤ (I.2 : ℝ)

/-- A point lies in the scaled box `B`. -/
def InNB (B : List (ℕ × ℕ)) (x : ℕ → ℝ) : Prop := ∀ i, IN (gN B i) (SN * x i)

lemma SN_pos : (0 : ℝ) < SN := by unfold SN; positivity

lemma SN_cast : (SN : ℝ) = 625 * 2 ^ 64 := by unfold SN; push_cast; ring

lemma HN_cast : (HN : ℝ) = SN * (1 / 2) := by rw [SN_cast]; unfold HN; push_cast; ring

lemma TN_cast : (TN : ℝ) = (THq : ℝ) * (SN : ℝ) ^ 2 * TD := by
  unfold TN TD THq; push_cast; ring

lemma TD_pos : (0 : ℝ) < TD := by unfold TD; norm_num

lemma toQB_getD (B : List (ℕ × ℕ)) (i : ℕ) :
    (toQB B).getD i (0, 0) = (((gN B i).1 : ℚ) / SN, ((gN B i).2 : ℚ) / SN) := by
  unfold toQB gN
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases B[i]? <;> simp

lemma inB_of_inNB {B : List (ℕ × ℕ)} {x : ℕ → ℝ} (h : InNB B x) : InB (toQB B) x := by
  intro i
  rw [toQB_getD]
  obtain ⟨h1, h2⟩ := h i
  have hs := SN_pos
  push_cast
  constructor
  · rw [div_le_iff₀ hs]
    linarith
  · rw [le_div_iff₀ hs]
    linarith

lemma getD_set_nat (B : List (ℕ × ℕ)) (k i : ℕ) (p : ℕ × ℕ) :
    (B.set k p).getD i (0, 0) = if k = i ∧ k < B.length then p else B.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h1 : k = i
  · subst h1
    by_cases h2 : k < B.length
    · simp [h2]
    · simp [h2]
  · simp [h1]

lemma inNB_set (B : List (ℕ × ℕ)) (x : ℕ → ℝ) (hB : InNB B x) (q : ℕ) (p : ℕ × ℕ) (hp : IN p (SN * x q)) :
    InNB (B.set q p) x := by
  intro n
  unfold gN
  rw [getD_set_nat]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    exact hp
  · exact hB n

/-- `x`- and `y`-interval of center `k` in a scaled box. -/
def nX (B : List (ℕ × ℕ)) (k : Fin 12) : ℕ × ℕ := gN B (2 * k.val)
def nY (B : List (ℕ × ℕ)) (k : Fin 12) : ℕ × ℕ := gN B (2 * k.val + 1)

lemma nX_sound {B : List (ℕ × ℕ)} {G : Fin 12 → Pt} (hB : InNB B (envG G)) (k : Fin 12) :
    IN (nX B k) (SN * (G k).1) := by
  have h := hB (2 * k.val)
  rw [envG_fst] at h
  exact h

lemma nY_sound {B : List (ℕ × ℕ)} {G : Fin 12 → Pt} (hB : InNB B (envG G)) (k : Fin 12) :
    IN (nY B k) (SN * (G k).2) := by
  have h := hB (2 * k.val + 1)
  rw [envG_snd] at h
  exact h

lemma inNB_of_pts (B : List (ℕ × ℕ)) (hlen : B.length = 24) (G : Fin 12 → Pt)
    (h : ∀ k : Fin 12, IN (nX B k) (SN * (G k).1) ∧ IN (nY B k) (SN * (G k).2)) : InNB B (envG G) := by
  intro n
  rcases lt_or_ge n 24 with hn | hn
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have hm : m < 12 := by omega
      have e := envG_fst G ⟨m, hm⟩
      simp only at e
      rw [e]
      exact (h ⟨m, hm⟩).1
    · have hm : m < 12 := by omega
      have e := envG_snd G ⟨m, hm⟩
      simp only at e
      rw [e]
      exact (h ⟨m, hm⟩).2
  · unfold gN
    rw [envG_ge G n hn, List.getD_eq_default _ _ (by omega)]
    simp [IN]

/-! ## Distances in scaled units -/

/-- Gap between two scaled intervals (truncated subtraction: `0` if they meet). -/
def gapN (I J : ℕ × ℕ) : ℕ := max (J.1 - I.2) (I.1 - J.2)

/-- `|a - b|`. -/
def adN (a b : ℕ) : ℕ := (a - b) + (b - a)

lemma natsub_le (a b : ℕ) (u w : ℝ) (ha : (a : ℝ) ≤ w) (hb : u ≤ b) : ((a - b : ℕ) : ℝ) ≤ |u - w| := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le h]
    simp

lemma gapN_abs (I J : ℕ × ℕ) (u w : ℝ) (hu : IN I u) (hw : IN J w) : ((gapN I J : ℕ) : ℝ) ≤ |u - w| := by
  have h1 : ((J.1 - I.2 : ℕ) : ℝ) ≤ |u - w| := natsub_le _ _ u w hw.1 hu.2
  have h2 : ((I.1 - J.2 : ℕ) : ℝ) ≤ |u - w| := by
    have := natsub_le I.1 J.2 w u hu.1 hw.2
    rwa [abs_sub_comm] at this
  unfold gapN
  push_cast
  exact max_le h1 h2

lemma gapN_le (I J : ℕ × ℕ) (u w : ℝ) (hu : IN I u) (hw : IN J w) : ((gapN I J : ℕ) : ℝ) ^ 2 ≤ (u - w) ^ 2 := by
  have h := gapN_abs I J u w hu hw
  have h0 : (0 : ℝ) ≤ (gapN I J : ℕ) := Nat.cast_nonneg _
  nlinarith [sq_abs (u - w), abs_nonneg (u - w)]

lemma adN_cast (a b : ℕ) : ((adN a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold adN
  rcases le_total b a with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).mpr h])]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith [(Nat.cast_le (α := ℝ)).mpr h])]
    ring

lemma adN_sq (a b : ℕ) : ((adN a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by rw [adN_cast, sq_abs]

lemma inN_pt (a : ℕ) : IN (a, a) (a : ℝ) := ⟨le_refl _, le_refl _⟩

/-- The scaled point `(px, py)`. -/
noncomputable def ptN (px py : ℕ) : Pt := ((px : ℝ) / SN, (py : ℝ) / SN)

lemma ptN_x (px py : ℕ) : SN * (ptN px py).1 = px := by
  unfold ptN; field_simp [SN_pos.ne']
lemma ptN_y (px py : ℕ) : SN * (ptN px py).2 = py := by
  unfold ptN; field_simp [SN_pos.ne']

/-- Squared distance in scaled units. -/
lemma sqd_scale (p m : Pt) : (SN * p.1 - SN * m.1) ^ 2 + (SN * p.2 - SN * m.2) ^ 2 = (SN : ℝ) ^ 2 * sqd p m := by
  unfold sqd; ring

/-- From a scaled squared-distance bound to `THq`. -/
lemma thq_of_scaled {D : ℝ} (p m : Pt) (hD : D ≤ (SN : ℝ) ^ 2 * sqd p m) (h : (TN : ℝ) < TD * D) :
    (THq : ℝ) < sqd p m := by
  rw [TN_cast] at h
  have hs := SN_pos
  have ht := TD_pos
  have h2 : (THq : ℝ) * (SN ^ 2 * TD) < sqd p m * (SN ^ 2 * TD) := by nlinarith
  exact lt_of_mul_lt_mul_right h2 (by positivity)

lemma thq_le_of_scaled {D : ℝ} (p m : Pt) (hD : D ≤ (SN : ℝ) ^ 2 * sqd p m) (h : (TN : ℝ) ≤ TD * D) :
    (THq : ℝ) ≤ sqd p m := by
  rw [TN_cast] at h
  have hs := SN_pos
  have ht := TD_pos
  have h2 : (THq : ℝ) * (SN ^ 2 * TD) ≤ sqd p m * (SN ^ 2 * TD) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Separation of two scaled boxes by more than `√THq`. -/
def bsepN (X Y MX MY : ℕ × ℕ) : Bool := decide (TN < TD * (gapN X MX ^ 2 + gapN Y MY ^ 2))

theorem bsepN_sound (X Y MX MY : ℕ × ℕ) (h : bsepN X Y MX MY = true) (p m : Pt) (hpx : IN X (SN * p.1))
    (hpy : IN Y (SN * p.2)) (hmx : IN MX (SN * m.1)) (hmy : IN MY (SN * m.2)) : (THq : ℝ) < sqd p m := by
  simp only [bsepN, decide_eq_true_eq] at h
  have h' : (TN : ℝ) < TD * (((gapN X MX : ℕ) : ℝ) ^ 2 + ((gapN Y MY : ℕ) : ℝ) ^ 2) := by exact_mod_cast h
  have g1 := gapN_le X MX _ _ hpx hmx
  have g2 := gapN_le Y MY _ _ hpy hmy
  exact thq_of_scaled p m (by rw [← sqd_scale]; linarith) h'

/-! ## Contraction by a disk fact -/

def conSetN (B : List (ℕ × ℕ)) (f : Fin 12) (j v : ℕ) : List (ℕ × ℕ) :=
  match j with
  | 0 => B.set (2 * f.val) (max (nX B f).1 v, (nX B f).2)
  | 1 => B.set (2 * f.val) ((nX B f).1, min (nX B f).2 v)
  | 2 => B.set (2 * f.val + 1) (max (nY B f).1 v, (nY B f).2)
  | _ => B.set (2 * f.val + 1) ((nY B f).1, min (nY B f).2 v)

/-- The contraction of bound `j` of center `f` to `v` is valid for a center within `√THq` of the scaled point
`(ax, ay)`. -/
def conOKN (B : List (ℕ × ℕ)) (f : Fin 12) (ax ay j v : ℕ) : Bool :=
  match j with
  | 0 => decide (v ≤ ax) && decide (TN ≤ TD * ((ax - v) ^ 2 + gapN (ay, ay) (nY B f) ^ 2))
  | 1 => decide (ax ≤ v) && decide (TN ≤ TD * ((v - ax) ^ 2 + gapN (ay, ay) (nY B f) ^ 2))
  | 2 => decide (v ≤ ay) && decide (TN ≤ TD * ((ay - v) ^ 2 + gapN (ax, ax) (nX B f) ^ 2))
  | _ => decide (ay ≤ v) && decide (TN ≤ TD * ((v - ay) ^ 2 + gapN (ax, ax) (nX B f) ^ 2))

/-- One coordinate: a scaled coordinate `u` on the wrong side of `v` is farther than `|a - v|` from `a`. -/
lemma con_lo {a v : ℕ} {u g D : ℝ} (hv : v ≤ a) (hT : (TN : ℝ) ≤ TD * (((a - v : ℕ) : ℝ) ^ 2 + g))
    (hD : ((a : ℝ) - u) ^ 2 + g ≤ D) (hDT : TD * D < TN) : (v : ℝ) ≤ u := by
  have ht := TD_pos
  rw [Nat.cast_sub hv] at hT
  have hv' : (v : ℝ) ≤ a := by exact_mod_cast hv
  by_contra hlt
  have h1 : ((a : ℝ) - v) ^ 2 < ((a : ℝ) - u) ^ 2 := by nlinarith [not_le.mp hlt]
  nlinarith

lemma con_hi {a v : ℕ} {u g D : ℝ} (hv : a ≤ v) (hT : (TN : ℝ) ≤ TD * (((v - a : ℕ) : ℝ) ^ 2 + g))
    (hD : ((a : ℝ) - u) ^ 2 + g ≤ D) (hDT : TD * D < TN) : u ≤ (v : ℝ) := by
  have ht := TD_pos
  rw [Nat.cast_sub hv] at hT
  have hv' : (a : ℝ) ≤ v := by exact_mod_cast hv
  by_contra hlt
  have h1 : ((v : ℝ) - a) ^ 2 < ((a : ℝ) - u) ^ 2 := by nlinarith [not_le.mp hlt]
  nlinarith

theorem conOKN_sound (B : List (ℕ × ℕ)) (f : Fin 12) (ax ay j v : ℕ) (h : conOKN B f ax ay j v = true)
    (G : Fin 12 → Pt) (hB : InNB B (envG G)) (P : Pt) (hPx : SN * P.1 = ax) (hPy : SN * P.2 = ay)
    (hd : sqd P (G f) < (THq : ℝ)) : InNB (conSetN B f j v) (envG G) := by
  have hx := nX_sound hB f
  have hy := nY_sound hB f
  have gy := gapN_le (ay, ay) (nY B f) _ _ (inN_pt ay) hy
  have gx := gapN_le (ax, ax) (nX B f) _ _ (inN_pt ax) hx
  -- the scaled squared distance of the center from the point is below `TN / TD`
  have hDT : (TD : ℝ) * (((ax : ℝ) - SN * (G f).1) ^ 2 + ((ay : ℝ) - SN * (G f).2) ^ 2) < TN := by
    rw [← hPx, ← hPy, sqd_scale, TN_cast]
    have hs := SN_pos
    have ht := TD_pos
    have : (SN : ℝ) ^ 2 * sqd P (G f) < SN ^ 2 * THq := mul_lt_mul_of_pos_left hd (by positivity)
    nlinarith
  match j, h with
  | 0, h =>
    simp only [conOKN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (TN : ℝ) ≤ TD * (((ax - v : ℕ) : ℝ) ^ 2 + ((gapN (ay, ay) (nY B f) : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast h2
    have hv := con_lo (u := SN * (G f).1) h1 h2' (by linarith) hDT
    show InNB (B.set (2 * f.val) (max (nX B f).1 v, (nX B f).2)) (envG G)
    refine inNB_set B _ hB _ _ ⟨?_, ?_⟩ <;> rw [envG_fst]
    · push_cast
      exact max_le hx.1 hv
    · exact hx.2
  | 1, h =>
    simp only [conOKN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (TN : ℝ) ≤ TD * (((v - ax : ℕ) : ℝ) ^ 2 + ((gapN (ay, ay) (nY B f) : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast h2
    have hv := con_hi (u := SN * (G f).1) h1 h2' (by linarith) hDT
    show InNB (B.set (2 * f.val) ((nX B f).1, min (nX B f).2 v)) (envG G)
    refine inNB_set B _ hB _ _ ⟨?_, ?_⟩ <;> rw [envG_fst]
    · exact hx.1
    · push_cast
      exact le_min hx.2 hv
  | 2, h =>
    simp only [conOKN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (TN : ℝ) ≤ TD * (((ay - v : ℕ) : ℝ) ^ 2 + ((gapN (ax, ax) (nX B f) : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast h2
    have hv := con_lo (u := SN * (G f).2) h1 h2' (by linarith) hDT
    show InNB (B.set (2 * f.val + 1) (max (nY B f).1 v, (nY B f).2)) (envG G)
    refine inNB_set B _ hB _ _ ⟨?_, ?_⟩ <;> rw [envG_snd]
    · push_cast
      exact max_le hy.1 hv
    · exact hy.2
  | n + 3, h =>
    simp only [conOKN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (TN : ℝ) ≤ TD * (((v - ay : ℕ) : ℝ) ^ 2 + ((gapN (ax, ax) (nX B f) : ℕ) : ℝ) ^ 2) := by
      exact_mod_cast h2
    have hv := con_hi (u := SN * (G f).2) h1 h2' (by linarith) hDT
    show InNB (B.set (2 * f.val + 1) ((nY B f).1, min (nY B f).2 v)) (envG G)
    refine inNB_set B _ hB _ _ ⟨?_, ?_⟩ <;> rw [envG_snd]
    · exact hy.1
    · push_cast
      exact le_min hy.2 hv

/-! ## Anchors in scaled units -/

def anchorN : Fin 12 → ℕ × ℕ :=
  ![(0, 0), (0, SN), (SN, 0), (SN, SN), (5805 * 2 ^ 60, SN), (4195 * 2 ^ 60, 0), (SN, 5805 * 2 ^ 60),
    (6483 * 2 ^ 60, 3517 * 2 ^ 60), (0, 4195 * 2 ^ 60), (3517 * 2 ^ 60, 6483 * 2 ^ 60), (0, 0), (0, 0)]

theorem anchorN_rel : ∀ k : Fin 12, ((anchorN k).1 : ℚ) = SN * (anchorQ k).1 ∧
    ((anchorN k).2 : ℚ) = SN * (anchorQ k).2 := by
  decide +kernel

lemma anchorN_x (k : Fin 12) : SN * (anchor k).1 = (anchorN k).1 := by
  have h := (anchorN_rel k).1
  unfold anchor
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  simp only
  linarith

lemma anchorN_y (k : Fin 12) : SN * (anchor k).2 = (anchorN k).2 := by
  have h := (anchorN_rel k).2
  unfold anchor
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  push_cast at h'
  simp only
  linarith

/-! ## Exclusion tests -/

def inQN (px py : ℕ) : Bool := decide (px ≤ SN) && decide (py ≤ SN)

lemma inQN_sound {px py : ℕ} (h : inQN px py = true) : ptN px py ∈ Q := by
  simp only [inQN, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := SN_pos
  have h1 : (px : ℝ) ≤ SN := by exact_mod_cast h.1
  have h2 : (py : ℝ) ≤ SN := by exact_mod_cast h.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ptN]
  · positivity
  · rw [div_le_one hs]; exact h1
  · positivity
  · rw [div_le_one hs]; exact h2

def fixOKN (B : List (ℕ × ℕ)) (px py : ℕ) (f : Fin 12) : Bool :=
  inQN px py && allFin (fun m => decide (m = f) || bsepN (px, px) (py, py) (nX B m) (nY B m))

theorem fixN_sound (B : List (ℕ × ℕ)) (px py : ℕ) (f : Fin 12) (h : fixOKN B px py f = true) {r : ℝ}
    {G : Fin 12 → Pt} (hc : Cover Q G r) (hB : InNB B (envG G)) (hr : r ^ 2 < (THq : ℝ)) :
    sqd (ptN px py) (G f) ≤ r ^ 2 := by
  simp only [fixOKN, Bool.and_eq_true] at h
  apply owner_of_sep hc _ (inQN_sound h.1)
  intro m hm
  have e := allFin_sound h.2 m
  simp only [Bool.or_eq_true, decide_eq_true_eq, hm, false_or] at e
  have := bsepN_sound _ _ _ _ e (ptN px py) (G m) (by rw [ptN_x]; exact inN_pt px) (by rw [ptN_y]; exact inN_pt py)
    (nX_sound hB m) (nY_sound hB m)
  linarith

def farOKN (B : List (ℕ × ℕ)) (k : Fin 12) : Bool :=
  decide (k.val < 10) && bsepN ((anchorN k).1, (anchorN k).1) ((anchorN k).2, (anchorN k).2) (nX B k) (nY B k)

def uncOKN (B : List (ℕ × ℕ)) (px py : ℕ) : Bool :=
  inQN px py && allFin (fun m => bsepN (px, px) (py, py) (nX B m) (nY B m))

def pfarN (B : List (ℕ × ℕ)) (px py : ℕ) : Bool :=
  inQN px py && allFin (fun m => decide (10 ≤ m.val) || bsepN (px, px) (py, py) (nX B m) (nY B m))

def psepN (x1 y1 x2 y2 : ℕ) : Bool := decide (4 * TN < TD * (adN x1 x2 ^ 2 + adN y1 y2 ^ 2))

def pigOKN (B : List (ℕ × ℕ)) (x1 y1 x2 y2 x3 y3 : ℕ) : Bool :=
  pfarN B x1 y1 && pfarN B x2 y2 && pfarN B x3 y3 && psepN x1 y1 x2 y2 && psepN x1 y1 x3 y3 && psepN x2 y2 x3 y3

def empOKN (B : List (ℕ × ℕ)) (f : Fin 12) : Bool :=
  decide ((nX B f).2 < (nX B f).1) || decide ((nY B f).2 < (nY B f).1)

/-- Center `10` strictly above the diagonal `y = x`. -/
def kyOKN (B : List (ℕ × ℕ)) : Bool := decide ((nX B 10).2 < (nY B 10).1)

/-- Center `10` strictly above the antidiagonal `x + y = 1`. -/
def ksOKN (B : List (ℕ × ℕ)) : Bool := decide (SN < (nX B 10).1 + (nY B 10).1)

def dmaxIN (I : ℕ × ℕ) : ℕ := max (adN I.1 HN ^ 2) (adN I.2 HN ^ 2)

def ordOKN (B : List (ℕ × ℕ)) : Bool :=
  decide (dmaxIN (nX B 10) + dmaxIN (nY B 10) < gapN (nX B 11) (HN, HN) ^ 2 + gapN (nY B 11) (HN, HN) ^ 2)

theorem farOKN_sound (B : List (ℕ × ℕ)) (k : Fin 12) (h : farOKN B k = true) {r : ℝ} {G : Fin 12 → Pt}
    (hG : LCover r G) (hr : r ^ 2 < (THq : ℝ)) (hB : InNB B (envG G)) : False := by
  simp only [farOKN, Bool.and_eq_true, decide_eq_true_eq] at h
  have e := bsepN_sound _ _ _ _ h.2 (anchor k) (G k) (by rw [anchorN_x]; exact inN_pt _)
    (by rw [anchorN_y]; exact inN_pt _) (nX_sound hB k) (nY_sound hB k)
  have := hG.anc k h.1
  linarith

theorem uncOKN_sound (B : List (ℕ × ℕ)) (px py : ℕ) (h : uncOKN B px py = true) {r : ℝ} {G : Fin 12 → Pt}
    (hG : LCover r G) (hr : r ^ 2 < (THq : ℝ)) (hB : InNB B (envG G)) : False := by
  simp only [uncOKN, Bool.and_eq_true] at h
  obtain ⟨m, hm⟩ := hG.cov _ (inQN_sound h.1)
  have e := bsepN_sound _ _ _ _ (allFin_sound h.2 m) (ptN px py) (G m) (by rw [ptN_x]; exact inN_pt px)
    (by rw [ptN_y]; exact inN_pt py) (nX_sound hB m) (nY_sound hB m)
  linarith

lemma pfarN_owner (B : List (ℕ × ℕ)) (px py : ℕ) (h : pfarN B px py = true) {r : ℝ} {G : Fin 12 → Pt}
    (hG : LCover r G) (hr : r ^ 2 < (THq : ℝ)) (hB : InNB B (envG G)) :
    ∃ c : Fin 12, (c.val = 10 ∨ c.val = 11) ∧ sqd (ptN px py) (G c) ≤ r ^ 2 := by
  simp only [pfarN, Bool.and_eq_true] at h
  obtain ⟨c, hc⟩ := hG.cov _ (inQN_sound h.1)
  refine ⟨c, ?_, hc⟩
  have e := allFin_sound h.2 c
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with e | e
  · omega
  · have := bsepN_sound _ _ _ _ e (ptN px py) (G c) (by rw [ptN_x]; exact inN_pt px)
      (by rw [ptN_y]; exact inN_pt py) (nX_sound hB c) (nY_sound hB c)
    linarith

lemma psepN_sound {x1 y1 x2 y2 : ℕ} (h : psepN x1 y1 x2 y2 = true) :
    4 * (THq : ℝ) < sqd (ptN x1 y1) (ptN x2 y2) := by
  simp only [psepN, decide_eq_true_eq] at h
  have h' : ((4 * TN : ℕ) : ℝ) < TD * (((adN x1 x2 : ℕ) : ℝ) ^ 2 + ((adN y1 y2 : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast h
  rw [adN_sq, adN_sq] at h'
  push_cast at h'
  have e := sqd_scale (ptN x1 y1) (ptN x2 y2)
  rw [ptN_x, ptN_x, ptN_y, ptN_y] at e
  rw [TN_cast] at h'
  have hs := SN_pos
  have ht := TD_pos
  have h2 : 4 * (THq : ℝ) * (SN ^ 2 * TD) < sqd (ptN x1 y1) (ptN x2 y2) * (SN ^ 2 * TD) := by nlinarith
  exact lt_of_mul_lt_mul_right h2 (by positivity)

theorem pigOKN_sound (B : List (ℕ × ℕ)) (x1 y1 x2 y2 x3 y3 : ℕ) (h : pigOKN B x1 y1 x2 y2 x3 y3 = true) {r : ℝ}
    {G : Fin 12 → Pt} (hG : LCover r G) (hr : r ^ 2 < (THq : ℝ)) (hB : InNB B (envG G)) : False := by
  simp only [pigOKN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, s12⟩, s13⟩, s23⟩ := h
  obtain ⟨a, ha, da⟩ := pfarN_owner B x1 y1 h1 hG hr hB
  obtain ⟨b, hb, db⟩ := pfarN_owner B x2 y2 h2 hG hr hB
  obtain ⟨c, hc, dc⟩ := pfarN_owner B x3 y3 h3 hG hr hB
  have e12 := psepN_sound s12
  have e13 := psepN_sound s13
  have e23 := psepN_sound s23
  rcases two_of_three a b c ha hb hc with rfl | rfl | rfl
  · have := same_disk _ _ _ _ da db
    linarith
  · have := same_disk _ _ _ _ da dc
    linarith
  · have := same_disk _ _ _ _ db dc
    linarith

theorem empOKN_sound (B : List (ℕ × ℕ)) (f : Fin 12) (h : empOKN B f = true) {G : Fin 12 → Pt}
    (hB : InNB B (envG G)) : False := by
  simp only [empOKN, Bool.or_eq_true, decide_eq_true_eq] at h
  have hx := nX_sound hB f
  have hy := nY_sound hB f
  rcases h with h | h
  · have h' : ((nX B f).2 : ℝ) < (nX B f).1 := by exact_mod_cast h
    exact absurd (hx.1.trans hx.2) (not_le.mpr h')
  · have h' : ((nY B f).2 : ℝ) < (nY B f).1 := by exact_mod_cast h
    exact absurd (hy.1.trans hy.2) (not_le.mpr h')

theorem kyOKN_sound (B : List (ℕ × ℕ)) (h : kyOKN B = true) {G : Fin 12 → Pt} (hB : InNB B (envG G))
    (h10 : (G 10).2 ≤ (G 10).1) : False := by
  simp only [kyOKN, decide_eq_true_eq] at h
  have hx := nX_sound hB 10
  have hy := nY_sound hB 10
  have h' : ((nX B 10).2 : ℝ) < (nY B 10).1 := by exact_mod_cast h
  have hs := SN_pos
  have : SN * (G 10).1 < SN * (G 10).2 := by linarith [hx.2, hy.1]
  have := lt_of_mul_lt_mul_left this hs.le
  linarith

theorem ksOKN_sound (B : List (ℕ × ℕ)) (h : ksOKN B = true) {G : Fin 12 → Pt} (hB : InNB B (envG G))
    (h10 : (G 10).1 + (G 10).2 ≤ 1) : False := by
  simp only [ksOKN, decide_eq_true_eq] at h
  have hx := nX_sound hB 10
  have hy := nY_sound hB 10
  have h' : (SN : ℝ) < (nX B 10).1 + (nY B 10).1 := by exact_mod_cast h
  have hs := SN_pos
  have : SN * 1 < SN * ((G 10).1 + (G 10).2) := by linarith [hx.1, hy.1]
  have := lt_of_mul_lt_mul_left this hs.le
  linarith

lemma dmaxIN_sound (I : ℕ × ℕ) (u : ℝ) (hu : IN I u) : (u - HN) ^ 2 ≤ ((dmaxIN I : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := hu
  unfold dmaxIN
  push_cast
  rw [adN_sq, adN_sq]
  rcases le_total u (HN : ℝ) with h | h
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

theorem ordOKN_sound (B : List (ℕ × ℕ)) (h : ordOKN B = true) {G : Fin 12 → Pt} (hB : InNB B (envG G))
    (ho : sqd (G 11) ctr ≤ sqd (G 10) ctr) : False := by
  simp only [ordOKN, decide_eq_true_eq] at h
  have h' : (((dmaxIN (nX B 10) + dmaxIN (nY B 10) : ℕ)) : ℝ) <
      (((gapN (nX B 11) (HN, HN) ^ 2 + gapN (nY B 11) (HN, HN) ^ 2 : ℕ)) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have u1 := dmaxIN_sound _ _ (nX_sound hB 10)
  have u2 := dmaxIN_sound _ _ (nY_sound hB 10)
  have l1 := gapN_le (nX B 11) (HN, HN) _ (HN : ℕ) (nX_sound hB 11) (inN_pt _)
  have l2 := gapN_le (nY B 11) (HN, HN) _ (HN : ℕ) (nY_sound hB 11) (inN_pt _)
  have e9 := sqd_scale (G 10) ctr
  have e10 := sqd_scale (G 11) ctr
  have c1 : SN * ctr.1 = (HN : ℝ) := by rw [HN_cast]; rfl
  have c2 : SN * ctr.2 = (HN : ℝ) := by rw [HN_cast]; rfl
  rw [c1, c2] at e9 e10
  have hs := SN_pos
  have : (SN : ℝ) ^ 2 * sqd (G 11) ctr ≤ SN ^ 2 * sqd (G 10) ctr := mul_le_mul_of_nonneg_left ho (by positivity)
  linarith

/-! ## Box containment of scaled boxes (`tboxLE` for natural numbers) -/

def nboxLE : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => (decide (b.1 ≤ a.1) && decide (a.2 ≤ b.2)) && nboxLE as bs
  | _, _ => false

theorem nboxLE_sound : ∀ (A B : List (ℕ × ℕ)), nboxLE A B = true →
    ∀ i, (gN B i).1 ≤ (gN A i).1 ∧ (gN A i).2 ≤ (gN B i).2
  | [], [], _, i => by simp [gN]
  | a :: as, b :: bs, h, i => by
    simp only [nboxLE, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa [gN] using h.1
    | succ n => simpa [gN] using nboxLE_sound as bs h.2 n
  | [], _ :: _, h, _ => by simp [nboxLE] at h
  | _ :: _, [], h, _ => by simp [nboxLE] at h

theorem inNB_mono (A B : List (ℕ × ℕ)) (h : nboxLE A B = true) (x : ℕ → ℝ) (hx : InNB A x) : InNB B x := by
  intro i
  obtain ⟨h1, h2⟩ := nboxLE_sound A B h i
  have h1' : ((gN B i).1 : ℝ) ≤ (gN A i).1 := by exact_mod_cast h1
  have h2' : ((gN A i).2 : ℝ) ≤ (gN B i).2 := by exact_mod_cast h2
  exact ⟨h1'.trans (hx i).1, (hx i).2.trans h2'⟩

/-! ## Goodness of scaled boxes -/

/-- `FGood` (`T1_tree.lean`) for scaled boxes. -/
def FGoodN (Goal : (Fin 12 → Pt) → Prop) (B : List (ℕ × ℕ)) : Prop :=
  ∀ (r : ℝ) (G : Fin 12 → Pt), LCover r G → r ^ 2 < 409155354 / 10000000000 →
    (G 10).2 ≤ (G 10).1 → (G 10).1 + (G 10).2 ≤ 1 → sqd (G 11) ctr ≤ sqd (G 10) ctr → InNB B (envG G) → Goal G

/-- A relaxation leaf (`leaf_sound`) on the rational box of a scaled box. -/
theorem fgoodN_of_leaf (Goal : (Fin 12 → Pt) → Prop) (B : List (ℕ × ℕ)) (c : Cert) (h : chkLeaf (toQB B) c = true) :
    FGoodN Goal B :=
  fun r G hG hr _ _ _ hB => (leaf_sound (toQB B) c h r G hG hr (inB_of_inNB hB)).elim

/-! ## The stack machine -/

inductive NIns : Type
  | anc : Fin 12 → ℕ → ℕ → NIns
  | own : Fin 12 → ℕ → ℕ → ℕ → ℕ → NIns
  | far : Fin 12 → NIns
  | unc : ℕ → ℕ → NIns
  | pig : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → NIns
  | emp : Fin 12 → NIns
  | ky : NIns
  | ks : NIns
  | ord : NIns
  | acc : ℕ → NIns
  | split : ℕ → ℕ → NIns
  | reg : ℕ → NIns

/-- Lower and upper part of a split of variable `q` at `m`. -/
def nLo (B : List (ℕ × ℕ)) (q m : ℕ) : List (ℕ × ℕ) := B.set q ((gN B q).1, m)
def nHi (B : List (ℕ × ℕ)) (q m : ℕ) : List (ℕ × ℕ) := B.set q (m, (gN B q).2)

lemma nsplit_cases (B : List (ℕ × ℕ)) (q m : ℕ) (x : ℕ → ℝ) (hB : InNB B x) :
    InNB (nLo B q m) x ∨ InNB (nHi B q m) x := by
  rcases le_total (SN * x q) (m : ℝ) with h | h
  · exact Or.inl (inNB_set B x hB q _ ⟨(hB q).1, h⟩)
  · exact Or.inr (inNB_set B x hB q _ ⟨h, (hB q).2⟩)

/-- The checker on scaled boxes: `NA` the acceptance boxes, `regs` the boxes treated as good. -/
def runN (NA : List (List (ℕ × ℕ))) (regs : List (List (ℕ × ℕ))) : List NIns → List (List (ℕ × ℕ)) → Bool
  | [], stk => stk.isEmpty
  | _ :: _, [] => false
  | .anc k j v :: rest, B :: stk =>
      decide (k.val < 10) && conOKN B k (anchorN k).1 (anchorN k).2 j v && runN NA regs rest (conSetN B k j v :: stk)
  | .own f j v px py :: rest, B :: stk =>
      fixOKN B px py f && conOKN B f px py j v && runN NA regs rest (conSetN B f j v :: stk)
  | .far k :: rest, B :: stk => farOKN B k && runN NA regs rest stk
  | .unc px py :: rest, B :: stk => uncOKN B px py && runN NA regs rest stk
  | .pig x1 y1 x2 y2 x3 y3 :: rest, B :: stk => pigOKN B x1 y1 x2 y2 x3 y3 && runN NA regs rest stk
  | .emp f :: rest, B :: stk => empOKN B f && runN NA regs rest stk
  | .ky :: rest, B :: stk => kyOKN B && runN NA regs rest stk
  | .ks :: rest, B :: stk => ksOKN B && runN NA regs rest stk
  | .ord :: rest, B :: stk => ordOKN B && runN NA regs rest stk
  | .acc j :: rest, B :: stk => decide (j < NA.length) && nboxLE B (NA.getD j []) && runN NA regs rest stk
  | .split q m :: rest, B :: stk => runN NA regs rest (nLo B q m :: nHi B q m :: stk)
  | .reg j :: rest, B :: stk => decide (j < regs.length) && nboxLE B (regs.getD j []) && runN NA regs rest stk

lemma fgoodN_of_false (Goal : (Fin 12 → Pt) → Prop) (B : List (ℕ × ℕ))
    (h : ∀ (r : ℝ) (G : Fin 12 → Pt), LCover r G → r ^ 2 < (THq : ℝ) → (G 10).2 ≤ (G 10).1 →
      (G 10).1 + (G 10).2 ≤ 1 → sqd (G 11) ctr ≤ sqd (G 10) ctr → InNB B (envG G) → False) : FGoodN Goal B :=
  fun r G hG hr h1 h2 h3 hB => (h r G hG (by rw [THq_eq]; exact hr) h1 h2 h3 hB).elim

lemma fgoodN_cons {Goal : (Fin 12 → Pt) → Prop} {B : List (ℕ × ℕ)} {stk : List (List (ℕ × ℕ))}
    (h0 : FGoodN Goal B) (h1 : ∀ C ∈ stk, FGoodN Goal C) : ∀ C ∈ B :: stk, FGoodN Goal C := by
  intro C hC
  rcases List.mem_cons.mp hC with rfl | hC
  · exact h0
  · exact h1 C hC

theorem fgoodN_mono (Goal : (Fin 12 → Pt) → Prop) (A B : List (ℕ × ℕ)) (h : nboxLE A B = true)
    (hB : FGoodN Goal B) : FGoodN Goal A :=
  fun r G hG hr h1 h2 h3 hA => hB r G hG hr h1 h2 h3 (inNB_mono A B h _ hA)

theorem runN_sound (Goal : (Fin 12 → Pt) → Prop) (NA : List (List (ℕ × ℕ)))
    (hNA : ∀ A ∈ NA, ∀ G, InNB A (envG G) → Goal G)
    (regs : List (List (ℕ × ℕ))) (hregs : ∀ R ∈ regs, FGoodN Goal R) :
    ∀ (ins : List NIns) (stk : List (List (ℕ × ℕ))), runN NA regs ins stk = true → ∀ B ∈ stk, FGoodN Goal B := by
  intro ins
  induction ins with
  | nil =>
    intro stk h B hB
    simp only [runN, List.isEmpty_iff] at h
    subst h
    simp at hB
  | cons I rest ih =>
    intro stk h
    cases stk with
    | nil => simp [runN] at h
    | cons B stk =>
      cases I with
      | anc k j v =>
        simp only [runN, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hk, hc⟩, hr⟩ := h
        have H := ih _ hr
        refine fgoodN_cons ?_ (fun C hC => H C (List.mem_cons_of_mem _ hC))
        intro r G hG hr2 h1 h2 h3 hB
        refine H _ (List.mem_cons_self ..) r G hG hr2 h1 h2 h3
          (conOKN_sound B k _ _ j v hc G hB (anchor k) (anchorN_x k) (anchorN_y k) ?_)
        have := hG.anc k hk
        rw [THq_eq]
        exact lt_of_le_of_lt this hr2
      | own f j v px py =>
        simp only [runN, Bool.and_eq_true] at h
        obtain ⟨⟨hf, hc⟩, hr⟩ := h
        have H := ih _ hr
        refine fgoodN_cons ?_ (fun C hC => H C (List.mem_cons_of_mem _ hC))
        intro r G hG hr2 h1 h2 h3 hB
        have hr' : r ^ 2 < (THq : ℝ) := by rw [THq_eq]; exact hr2
        refine H _ (List.mem_cons_self ..) r G hG hr2 h1 h2 h3
          (conOKN_sound B f _ _ j v hc G hB (ptN px py) (ptN_x px py) (ptN_y px py) ?_)
        exact lt_of_le_of_lt (fixN_sound B px py f hf hG.cover hB hr') hr'
      | far k =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G hG hr _ _ _ hB => farOKN_sound B k h.1 hG hr hB) (ih _ h.2)
      | unc px py =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G hG hr _ _ _ hB => uncOKN_sound B px py h.1 hG hr hB)
          (ih _ h.2)
      | pig x1 y1 x2 y2 x3 y3 =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons
          (fgoodN_of_false Goal B fun r G hG hr _ _ _ hB => pigOKN_sound B _ _ _ _ _ _ h.1 hG hr hB) (ih _ h.2)
      | emp f =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G _ _ _ _ _ hB => empOKN_sound B f h.1 hB) (ih _ h.2)
      | ky =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G _ _ h1 _ _ hB => kyOKN_sound B h.1 hB h1) (ih _ h.2)
      | ks =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G _ _ _ h2 _ hB => ksOKN_sound B h.1 hB h2) (ih _ h.2)
      | ord =>
        simp only [runN, Bool.and_eq_true] at h
        exact fgoodN_cons (fgoodN_of_false Goal B fun r G _ _ _ _ ho hB => ordOKN_sound B h.1 hB ho) (ih _ h.2)
      | acc j =>
        simp only [runN, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hj, hle⟩, hr⟩ := h
        have hmem : NA.getD j [] ∈ NA := by
          rw [List.getD_eq_getElem _ _ hj]
          exact List.getElem_mem hj
        exact fgoodN_cons (fun r G _ _ _ _ _ hB => hNA _ hmem G (inNB_mono B _ hle _ hB)) (ih _ hr)
      | split q m =>
        simp only [runN] at h
        have H := ih _ h
        refine fgoodN_cons ?_ (fun C hC => H C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
        intro r G hG hr h1 h2 h3 hB
        rcases nsplit_cases B q m _ hB with hL | hU
        · exact H _ (List.mem_cons_self ..) r G hG hr h1 h2 h3 hL
        · exact H _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) r G hG hr h1 h2 h3 hU
      | reg j =>
        simp only [runN, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hj, hle⟩, hr⟩ := h
        have hmem : regs.getD j [] ∈ regs := by
          rw [List.getD_eq_getElem _ _ hj]
          exact List.getElem_mem hj
        exact fgoodN_cons (fgoodN_mono Goal B _ hle (hregs _ hmem)) (ih _ hr)

theorem runN_root (Goal : (Fin 12 → Pt) → Prop) (NA : List (List (ℕ × ℕ)))
    (hNA : ∀ A ∈ NA, ∀ G, InNB A (envG G) → Goal G)
    (regs : List (List (ℕ × ℕ))) (hregs : ∀ R ∈ regs, FGoodN Goal R) (ins : List NIns) (B : List (ℕ × ℕ))
    (h : runN NA regs ins [B] = true) : FGoodN Goal B :=
  runN_sound Goal NA hNA regs hregs ins [B] h B (List.mem_singleton_self B)

/-! ## Acceptance boxes (p = 12) -/

lemma inB_of_pts (B : List (ℚ × ℚ)) (hlen : B.length = 24) (G : Fin 12 → Pt)
    (h : ∀ k : Fin 12, InI (gX B k) (G k).1 ∧ InI (gY B k) (G k).2) : InB B (envG G) := by
  intro n
  rcases lt_or_ge n 24 with hn | hn
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have hm : m < 12 := by omega
      have e := envG_fst G ⟨m, hm⟩
      simp only at e
      rw [e]
      exact (h ⟨m, hm⟩).1
    · have hm : m < 12 := by omega
      have e := envG_snd G ⟨m, hm⟩
      simp only at e
      rw [e]
      exact (h ⟨m, hm⟩).2
  · rw [envG_ge G n hn, List.getD_eq_default _ _ (by omega)]
    simp

/-- The interval of `1 - x`. -/
def flipQ (I : ℚ × ℚ) : ℚ × ℚ := (1 - I.2, 1 - I.1)

lemma flipQ_sound (I : ℚ × ℚ) (x : ℝ) (h : InI I x) : InI (flipQ I) (1 - x) := by
  obtain ⟨h1, h2⟩ := h
  unfold flipQ InI
  push_cast
  constructor <;> linarith

/-- The coordinate intervals of `symm t p` from those of `p`. -/
def symI (t : Fin 8) (X Y : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ![(X, Y), (flipQ X, Y), (X, flipQ Y), (flipQ X, flipQ Y), (Y, X), (flipQ Y, X), (Y, flipQ X), (flipQ Y, flipQ X)] t

lemma symI_sound (t : Fin 8) (X Y : ℚ × ℚ) (p : Pt) (hx : InI X p.1) (hy : InI Y p.2) :
    InI (symI t X Y).1 (symm t p).1 ∧ InI (symI t X Y).2 (symm t p).2 := by
  have fx := flipQ_sound X p.1 hx
  have fy := flipQ_sound Y p.2 hy
  fin_cases t <;> simp only [symI, symm] <;> simp <;> exact ⟨by assumption, by assumption⟩

/-- Interval inclusion `I ⊆ J`. -/
def subQ (I J : ℚ × ℚ) : Bool := decide (J.1 ≤ I.1) && decide (I.2 ≤ J.2)

lemma subQ_sound {I J : ℚ × ℚ} (h : subQ I J = true) {x : ℝ} (hx : InI I x) : InI J x := by
  simp only [subQ, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (J.1 : ℝ) ≤ I.1 := by exact_mod_cast h.1
  have h2 : (I.2 : ℝ) ≤ J.2 := by exact_mod_cast h.2
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

/-- The image of the box `A` under the symmetry `t` and the relabeling `π` lies in the near-field box `BBN`. -/
def accOK (t : Fin 8) (π : Fin 12 → Fin 12) (A : List (ℚ × ℚ)) : Bool :=
  decide (BBN.length = 24) &&
    allFin (fun i => subQ (symI t (gX A (π i)) (gY A (π i))).1 (gX BBN i) &&
      subQ (symI t (gX A (π i)) (gY A (π i))).2 (gY BBN i))

theorem accOK_sound (t : Fin 8) (π : Fin 12 → Fin 12) (A : List (ℚ × ℚ)) (h : accOK t π A = true)
    (hπ : Function.Surjective π) (G : Fin 12 → Pt) (hA : InB A (envG G)) : NGoal G := by
  simp only [accOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨t, π, hπ, ?_⟩
  show InB BBN (envG (fun i => symm t (G (π i))))
  apply inB_of_pts BBN h.1
  intro k
  have e := allFin_sound h.2 k
  simp only [Bool.and_eq_true] at e
  have s := symI_sound t _ _ (G (π k)) (gX_sound hA (π k)) (gY_sound hA (π k))
  exact ⟨subQ_sound e.1 s.1, subQ_sound e.2 s.2⟩

/-- A scaled acceptance box. -/
theorem acc_good (t : Fin 8) (π : Fin 12 → Fin 12) (A : List (ℕ × ℕ)) (h : accOK t π (toQB A) = true)
    (hπ : Function.Surjective π) : ∀ G, InNB A (envG G) → NGoal G :=
  fun G hA => accOK_sound t π _ h hπ G (inB_of_inNB hA)

/-! ## Root box and the far-field statement -/

def rcLoN (a l : ℕ) : Bool := decide (l = 0) || (decide (l ≤ a) && decide (TN ≤ TD * (a - l) ^ 2))
def rcHiN (a h : ℕ) : Bool := decide (SN ≤ h) || (decide (a ≤ h) && decide (TN ≤ TD * (h - a) ^ 2))

/-- The scaled root box contains every normalized labeled covering at `r² < THq`. -/
def rootOKN (B : List (ℕ × ℕ)) : Bool :=
  decide (B.length = 24) &&
    allFin (fun k =>
      if k.val < 10 then
        rcLoN (anchorN k).1 (nX B k).1 && rcHiN (anchorN k).1 (nX B k).2 && rcLoN (anchorN k).2 (nY B k).1 &&
          rcHiN (anchorN k).2 (nY B k).2
      else if k.val = 10 then
        decide ((nX B k).1 = 0) && decide (SN ≤ (nX B k).2) && decide ((nY B k).1 = 0) && decide (HN ≤ (nY B k).2)
      else
        decide ((nX B k).1 = 0) && decide (SN ≤ (nX B k).2) && decide ((nY B k).1 = 0) &&
          decide (SN ≤ (nY B k).2))

lemma rcLoN_sound {a l : ℕ} (h : rcLoN a l = true) {u D : ℝ} (hu : 0 ≤ u) (hd : ((a : ℝ) - u) ^ 2 ≤ D)
    (hDT : TD * D < TN) : (l : ℝ) ≤ u := by
  simp only [rcLoN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · rw [h]
    simpa using hu
  · have h2' : (TN : ℝ) ≤ TD * (((a - l : ℕ) : ℝ) ^ 2 + 0) := by rw [add_zero]; exact_mod_cast h2
    exact con_lo h1 h2' (by linarith) hDT

lemma rcHiN_sound {a h : ℕ} (hh : rcHiN a h = true) {u D : ℝ} (hu : u ≤ SN) (hd : ((a : ℝ) - u) ^ 2 ≤ D)
    (hDT : TD * D < TN) : u ≤ (h : ℝ) := by
  simp only [rcHiN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hh with hh | ⟨h1, h2⟩
  · have : (SN : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  · have h2' : (TN : ℝ) ≤ TD * (((h - a : ℕ) : ℝ) ^ 2 + 0) := by rw [add_zero]; exact_mod_cast h2
    exact con_hi h1 h2' (by linarith) hDT

theorem rootOKN_sound (B : List (ℕ × ℕ)) (h : rootOKN B = true) {r : ℝ} {G : Fin 12 → Pt} (hG : LCover r G)
    (hr : r ^ 2 < (THq : ℝ)) (h1 : (G 10).2 ≤ (G 10).1) (h2 : (G 10).1 + (G 10).2 ≤ 1) : InNB B (envG G) := by
  simp only [rootOKN, Bool.and_eq_true, decide_eq_true_eq] at h
  apply inNB_of_pts B h.1 G
  intro k
  have e := allFin_sound h.2 k
  obtain ⟨q1, q2, q3, q4⟩ := hG.memQ k
  have hs := SN_pos
  have ux0 : 0 ≤ SN * (G k).1 := by positivity
  have uy0 : 0 ≤ SN * (G k).2 := by positivity
  have ux1 : SN * (G k).1 ≤ SN := by nlinarith
  have uy1 : SN * (G k).2 ≤ SN := by nlinarith
  split_ifs at e with hk h10
  · simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    have ha := hG.anc k hk
    have hd : sqd (anchor k) (G k) < (THq : ℝ) := lt_of_le_of_lt ha hr
    have hDT : (TD : ℝ) * ((((anchorN k).1 : ℝ) - SN * (G k).1) ^ 2 + (((anchorN k).2 : ℝ) - SN * (G k).2) ^ 2)
        < TN := by
      rw [← anchorN_x, ← anchorN_y, sqd_scale, TN_cast]
      have ht := TD_pos
      have : (SN : ℝ) ^ 2 * sqd (anchor k) (G k) < SN ^ 2 * THq := mul_lt_mul_of_pos_left hd (by positivity)
      nlinarith
    have s1 := sq_nonneg (((anchorN k).1 : ℝ) - SN * (G k).1)
    have s2 := sq_nonneg (((anchorN k).2 : ℝ) - SN * (G k).2)
    exact ⟨⟨rcLoN_sound e1 ux0 (by linarith) hDT, rcHiN_sound e2 ux1 (by linarith) hDT⟩,
      ⟨rcLoN_sound e3 uy0 (by linarith) hDT, rcHiN_sound e4 uy1 (by linarith) hDT⟩⟩
  · have hk10 : k = 10 := Fin.ext h10
    subst hk10
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    have e2' : (SN : ℝ) ≤ (nX B 10).2 := by exact_mod_cast e2
    have e4' : (HN : ℝ) ≤ (nY B 10).2 := by exact_mod_cast e4
    rw [HN_cast] at e4'
    have hy : (G 10).2 ≤ 1 / 2 := by linarith
    have a2 : SN * (G 10).2 ≤ SN * (1 / 2) := mul_le_mul_of_nonneg_left hy hs.le
    refine ⟨⟨?_, by linarith⟩, ⟨?_, by linarith⟩⟩
    · rw [e1]; simpa using ux0
    · rw [e3]; simpa using uy0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    have e2' : (SN : ℝ) ≤ (nX B k).2 := by exact_mod_cast e2
    have e4' : (SN : ℝ) ≤ (nY B k).2 := by exact_mod_cast e4
    refine ⟨⟨?_, by linarith⟩, ⟨?_, by linarith⟩⟩
    · rw [e1]; simpa using ux0
    · rw [e3]; simpa using uy0

/-- A good scaled root box gives (FFO). -/
theorem FFO_of_goodN (B : List (ℕ × ℕ)) (hroot : rootOKN B = true) (hB : FGoodN NGoal B) : FarFieldO := by
  intro r G hG hr h1 h2 h3
  have hr2 := sq_lt_THq hG.nonneg hr
  exact hB r G hG hr2 h1 h2 h3 (rootOKN_sound B hroot hG (by rw [THq_eq]; exact hr2) h1 h2)

/-- **Main theorem from a good scaled root box.**  `rho 12 Q = R12`, `R12` is the least radius of a twelve-disk
covering of `Q`, finite non-attainment (N2), and the far-field statement `FarField`. -/
theorem main_of_goodN (B : List (ℕ × ℕ)) (hroot : rootOKN B = true) (hB : FGoodN NGoal B) :
    (rho 12 Q = R12 ∧ IsLeast {r : ℝ | ∃ F : Fin 12 → Pt, Cover Q F r} R12 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 12 (V : Set Pt) < rho 12 Q) ∧ FarField :=
  ⟨main_of_FF (FF_of_L (L_of_FFO (FFO_of_goodN B hroot hB))), FF_of_L (L_of_FFO (FFO_of_goodN B hroot hB))⟩

end P12
