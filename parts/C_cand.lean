/-!
# Claim C0 for the handoff system, the candidate root and the radius `R12`
-/

namespace P12

/-- **Claim C0.** The handoff system (`sysR`, 45 equations) has exactly one solution in the box `Bx`. -/
theorem C0 : ∃! z : Fin 45 → ℝ, z ∈ Bx ∧ sysR z = 0 := by
  simp only [sysR_eq]
  exact C0sys

/-- The candidate root, its squared radius `t*` and the radius `R12 = √t*`. -/
noncomputable def zs : Fin 45 → ℝ := Classical.choose C0.exists
noncomputable def tStar : ℝ := zs 12
noncomputable def R12 : ℝ := Real.sqrt tStar

lemma zs_spec : zs ∈ Bx ∧ sysR zs = 0 := Classical.choose_spec C0.exists

lemma zs_bounds (i : Fin 45) : mR i - 1 / 10 ^ 35 ≤ zs i ∧ zs i ≤ mR i + 1 / 10 ^ 35 :=
  (mem_Bx_iff zs).1 zs_spec.1 i

lemma mR_val (i : Fin 45) : mR i = (mL.getD i 0 : ℝ) / 10 ^ 40 := rfl

lemma tStar_bounds : (409155353549599427040430693319738219915 / 10 ^ 40 : ℝ) - 1 / 10 ^ 35 ≤ tStar ∧
    tStar ≤ (409155353549599427040430693319738219915 / 10 ^ 40 : ℝ) + 1 / 10 ^ 35 := by
  have h := zs_bounds 12
  have hg : mL.getD 12 0 = 409155353549599427040430693319738219915 := rfl
  have hm : mR 12 = (409155353549599427040430693319738219915 / 10 ^ 40 : ℝ) := by
    show ((mL.getD 12 0 : ℤ) : ℝ) / 10 ^ 40 = _
    rw [hg]; norm_num
  rw [hm] at h
  exact h

lemma tStar_pos : 0 < tStar := by
  have h := tStar_bounds.1
  have : (0 : ℝ) < (409155353549599427040430693319738219915 / 10 ^ 40 : ℝ) - 1 / 10 ^ 35 := by
    norm_num
  linarith

/-- The radius is positive. -/
lemma R12_pos : 0 < R12 := Real.sqrt_pos.2 tStar_pos

lemma R12_sq : R12 ^ 2 = tStar := Real.sq_sqrt tStar_pos.le

/-- Rational bracket of the radius (20 decimals). -/
theorem R12_bracket : (20227588920818008037 / 10 ^ 20 : ℝ) < R12 ∧ R12 < 20227588920818008038 / 10 ^ 20 := by
  have ht := tStar_bounds
  have hlo : ((20227588920818008037 / 10 ^ 20 : ℝ)) ^ 2 < tStar := by
    refine lt_of_lt_of_le ?_ ht.1; norm_num
  have hhi : tStar < ((20227588920818008038 / 10 ^ 20 : ℝ)) ^ 2 := by
    refine lt_of_le_of_lt ht.2 ?_; norm_num
  constructor
  · rw [show (20227588920818008037 / 10 ^ 20 : ℝ) = Real.sqrt ((20227588920818008037 / 10 ^ 20 : ℝ) ^ 2) by
      rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_lt_sqrt (by positivity) hlo
  · rw [show (20227588920818008038 / 10 ^ 20 : ℝ) = Real.sqrt ((20227588920818008038 / 10 ^ 20 : ℝ) ^ 2) by
      rw [Real.sqrt_sq]; positivity]
    exact Real.sqrt_lt_sqrt tStar_pos.le hhi

end P12
