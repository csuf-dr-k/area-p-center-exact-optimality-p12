/-!
# Far-field leaf checker (step S0012): dual certificates

A dual certificate excludes a box of the variables `y` (center coordinates `y (2 k)`, `y (2 k + 1)` of disk `k`,
and witness-point coordinates `y p`, `y (p + 1)`): given contacts `c` (the point at `p` lies in the closed disk of
center `k` and radius `√r2`) with weights `μ_c ≥ 0` and a rational reference point `x0`, the convex function
`F(y) = Σ μ_c |P_c - G_c|²` satisfies `F(y) ≤ (Σ μ_c) r2` on the contacts and, by the tangent-plane inequality
`a² ≥ 2 a0 a - a0²`, `F(y) ≥ Σ_v g_v y_v - K` with rational `g_v`, `K`.  The kernel computes `g_v` and the
minimum of `Σ_v g_v y_v` over the rational box; if that minimum minus `K` exceeds `(Σ μ_c) T`, then
`r2 ≤ T` is impossible (`dual_sound`).

Own code (2026-12-12).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L1_dual.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

/-- A contact: the point at variables `px`, `px + 1` lies in the disk of center `k` (variables `2 k`, `2 k + 1`),
weight `μ`. -/
structure DC where
  k : ℕ
  px : ℕ
  μ : ℚ
  deriving Inhabited

/-- Reference differences of a contact at `x0`. -/
def DC.a0 (x0 : List ℚ) (c : DC) : ℚ := x0.getD c.px 0 - x0.getD (2 * c.k) 0
def DC.b0 (x0 : List ℚ) (c : DC) : ℚ := x0.getD (c.px + 1) 0 - x0.getD (2 * c.k + 1) 0

/-- Linear terms `(variable, coefficient)` of the tangent bound of one contact. -/
def DC.terms (x0 : List ℚ) (c : DC) : List (ℕ × ℚ) :=
  [(c.px, 2 * c.μ * c.a0 x0), (2 * c.k, -(2 * c.μ * c.a0 x0)),
   (c.px + 1, 2 * c.μ * c.b0 x0), (2 * c.k + 1, -(2 * c.μ * c.b0 x0))]

/-- Constant of the tangent bound of one contact. -/
def DC.kc (x0 : List ℚ) (c : DC) : ℚ := c.μ * (c.a0 x0 ^ 2 + c.b0 x0 ^ 2)

/-- Coefficient of variable `v` in a list of linear terms. -/
def coefOf : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 0
  | t :: ts, v => if t.1 = v then t.2 + coefOf ts v else coefOf ts v

/-- Lower bound of `g y` for `y` in `[lo, hi]`. -/
def minLin (g lo hi : ℚ) : ℚ := if g = 0 then 0 else min (g * lo) (g * hi)

/-- Minimum of the linear form over the box (variables `0 … n-1`). -/
def linMin (B : List (ℚ × ℚ)) (ts : List (ℕ × ℚ)) (n : ℕ) : ℚ :=
  ((List.range n).map fun v => minLin (coefOf ts v) (B.getD v (0, 0)).1 (B.getD v (0, 0)).2).sum

/-- All linear terms of a list of contacts. -/
def allTerms (x0 : List ℚ) : List DC → List (ℕ × ℚ)
  | [] => []
  | c :: cs => c.terms x0 ++ allTerms x0 cs

/-- Sum of the weights and of the constants. -/
def sumMu : List DC → ℚ
  | [] => 0
  | c :: cs => c.μ + sumMu cs

def sumK (x0 : List ℚ) : List DC → ℚ
  | [] => 0
  | c :: cs => c.kc x0 + sumK x0 cs

/-- The dual-certificate check with threshold `T`. -/
def dualOK (B : List (ℚ × ℚ)) (x0 : List ℚ) (cs : List DC) (T : ℚ) : Bool :=
  cs.all (fun c => decide (0 ≤ c.μ) && decide (c.px + 1 < B.length) && decide (2 * c.k + 1 < B.length)) &&
  decide (sumMu cs * T < linMin B (allTerms x0 cs) B.length - sumK x0 cs)

/-! ## Soundness -/

lemma lsum_rangeR (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma coefOf_cast (t : ℕ × ℚ) (ts : List (ℕ × ℚ)) (v : ℕ) :
    ((coefOf (t :: ts) v : ℚ) : ℝ) = (if t.1 = v then (t.2 : ℝ) else 0) + (coefOf ts v : ℝ) := by
  simp only [coefOf]
  split_ifs <;> push_cast <;> ring

/-- The linear terms evaluate to the coefficient form. -/
lemma terms_eval (y : ℕ → ℝ) (n : ℕ) :
    ∀ ts : List (ℕ × ℚ), (∀ t ∈ ts, t.1 < n) →
      (ts.map fun t => (t.2 : ℝ) * y t.1).sum = ∑ v ∈ Finset.range n, (coefOf ts v : ℝ) * y v
  | [], _ => by simp [coefOf]
  | t :: ts, h => by
    have ih := terms_eval y n ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    have ht : t.1 < n := h t List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [coefOf_cast, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.range n) t.1 (fun v => (t.2 : ℝ) * y v)]
    simp [Finset.mem_range.mpr ht]

lemma minLin_le (g lo hi : ℚ) (x : ℝ) (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    ((minLin g lo hi : ℚ) : ℝ) ≤ (g : ℝ) * x := by
  unfold minLin
  split_ifs with hg
  · simp [hg]
  · push_cast
    rcases le_total 0 (g : ℝ) with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h2 h)

lemma linMin_le (B : List (ℚ × ℚ)) (ts : List (ℕ × ℚ)) (n : ℕ) (y : ℕ → ℝ) (hB : InB B y) :
    ((linMin B ts n : ℚ) : ℝ) ≤ ∑ v ∈ Finset.range n, (coefOf ts v : ℝ) * y v := by
  unfold linMin
  rw [Rat.cast_list_sum, List.map_map, ← lsum_rangeR]
  apply List.sum_le_sum
  intro v _
  exact minLin_le _ _ _ _ (hB v).1 (hB v).2

lemma allTerms_mem (x0 : List ℚ) (n : ℕ) :
    ∀ cs : List DC, (∀ c ∈ cs, c.px + 1 < n ∧ 2 * c.k + 1 < n) → ∀ t ∈ allTerms x0 cs, t.1 < n
  | [], _, t, ht => by simp [allTerms] at ht
  | c :: cs, h, t, ht => by
    simp only [allTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨h1, h2⟩ := h c List.mem_cons_self
      simp only [DC.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp only <;> omega
    · exact allTerms_mem x0 n cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) t ht

/-- Tangent bound for one contact. -/
lemma tangent (μ a b a0 b0 : ℝ) (hμ : 0 ≤ μ) :
    2 * μ * a0 * a + 2 * μ * b0 * b - μ * (a0 ^ 2 + b0 ^ 2) ≤ μ * (a ^ 2 + b ^ 2) := by
  have : 0 ≤ μ * ((a - a0) ^ 2 + (b - b0) ^ 2) := mul_nonneg hμ (by positivity)
  nlinarith

/-- The value of the contact function. -/
noncomputable def cval (y : ℕ → ℝ) (c : DC) : ℝ :=
  (y c.px - y (2 * c.k)) ^ 2 + (y (c.px + 1) - y (2 * c.k + 1)) ^ 2

lemma lower_main (x0 : List ℚ) (y : ℕ → ℝ) :
    ∀ cs : List DC, (∀ c ∈ cs, 0 ≤ c.μ) →
      ((allTerms x0 cs).map fun t => (t.2 : ℝ) * y t.1).sum - (sumK x0 cs : ℝ) ≤
        (cs.map fun c => (c.μ : ℝ) * cval y c).sum
  | [], _ => by simp [allTerms, sumK]
  | c :: cs, h => by
    have ih := lower_main x0 y cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    have hμ : (0 : ℝ) ≤ (c.μ : ℝ) := by exact_mod_cast h c List.mem_cons_self
    have ht := tangent (c.μ : ℝ) (y c.px - y (2 * c.k)) (y (c.px + 1) - y (2 * c.k + 1))
      (c.a0 x0 : ℝ) (c.b0 x0 : ℝ) hμ
    simp only [allTerms, sumK, List.map_append, List.sum_append, List.map_cons, List.sum_cons, DC.terms,
      List.map_nil, List.sum_nil, DC.kc, cval] at ih ⊢
    push_cast at ih ⊢
    linarith

lemma upper_main (y : ℕ → ℝ) (r2 : ℝ) :
    ∀ cs : List DC, (∀ c ∈ cs, 0 ≤ c.μ) → (∀ c ∈ cs, cval y c ≤ r2) →
      (cs.map fun c => (c.μ : ℝ) * cval y c).sum ≤ (sumMu cs : ℝ) * r2
  | [], _, _ => by simp [sumMu]
  | c :: cs, h, hc => by
    have ih := upper_main y r2 cs (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
    have hμ : (0 : ℝ) ≤ (c.μ : ℝ) := by exact_mod_cast h c List.mem_cons_self
    have h1 := mul_le_mul_of_nonneg_left (hc c List.mem_cons_self) hμ
    simp only [List.map_cons, List.sum_cons, sumMu]
    push_cast
    linarith

lemma sumMu_nonneg : ∀ cs : List DC, (∀ c ∈ cs, 0 ≤ c.μ) → 0 ≤ sumMu cs
  | [], _ => le_refl _
  | c :: cs, h => by
    simp only [sumMu]
    exact add_nonneg (h c List.mem_cons_self) (sumMu_nonneg cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- **Soundness of the dual-certificate check.** -/
theorem dual_sound (B : List (ℚ × ℚ)) (x0 : List ℚ) (cs : List DC) (T : ℚ) (h : dualOK B x0 cs T = true)
    (y : ℕ → ℝ) (hB : InB B y) (r2 : ℝ) (hr : r2 ≤ (T : ℝ)) (hc : ∀ c ∈ cs, cval y c ≤ r2) : False := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hall, hlt⟩ := h
  have hμ : ∀ c ∈ cs, 0 ≤ c.μ := fun c hc => (hall c hc).1.1
  have hix : ∀ c ∈ cs, c.px + 1 < B.length ∧ 2 * c.k + 1 < B.length := fun c hc => ⟨(hall c hc).1.2, (hall c hc).2⟩
  have e1 := terms_eval y B.length (allTerms x0 cs) (allTerms_mem x0 B.length cs hix)
  have e2 := linMin_le B (allTerms x0 cs) B.length y hB
  have e3 := lower_main x0 y cs hμ
  have e4 := upper_main y r2 cs hμ hc
  have e5 : (0 : ℝ) ≤ (sumMu cs : ℝ) := by exact_mod_cast sumMu_nonneg cs hμ
  have e6 : (sumMu cs : ℝ) * r2 ≤ (sumMu cs : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left hr e5
  have e7 : ((sumMu cs * T : ℚ) : ℝ) < ((linMin B (allTerms x0 cs) B.length - sumK x0 cs : ℚ) : ℝ) := by
    exact_mod_cast hlt
  push_cast at e7
  linarith

end P12
