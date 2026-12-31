/-!
# Far-field leaf checker (p = 12): pigeonhole radius bound

Thirteen points of `Q`, pairwise at squared distance at least `26717 / 200000`, so a covering of `Q` by twelve
closed disks of radius `r` has two of them in one disk and `r² ≥ 26717 / 800000` (`r ≥ 0.18275`).  The points are
an optimal 13-point spreading of the square found numerically (minimum distance 0.366096), rounded to multiples of
`1/1000` (discovery, `discovery/pig13.py`; the Lean statement below does not depend on how they were found).

Adapted from `Research/ExactOptimalityP11/leaf/parts/L0_pig.lean` (own code, p = 11: twelve points, eleven disks):
`pigPts`, `pigPts_mem`, `pigPts_sep`, `pig_sqd_le_two` (unchanged), `pigeon_r`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P12

/-- The thirteen test points. -/
noncomputable def pigPts : Fin 13 → Pt :=
  ![(11 / 1000, 0), (377 / 1000, 0), (1, 0), (86 / 125, 24 / 125), (0, 183 / 500), (183 / 500, 183 / 500),
    (1, 48 / 125), (611 / 1000, 129 / 200), (183 / 1000, 683 / 1000), (1, 3 / 4), (0, 1), (183 / 500, 1),
    (183 / 250, 1)]

lemma pigPts_mem (k : Fin 13) : pigPts k ∈ Q := by
  fin_cases k <;> simp only [pigPts, Q, Set.mem_ofPred_eq] <;> norm_num

lemma pigPts_sep (a b : Fin 13) (h : a ≠ b) : (26717 : ℝ) / 200000 ≤ sqd (pigPts a) (pigPts b) := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl h
    | (simp only [pigPts, sqd]; norm_num)

/-- Two points of one closed disk: `|u - w|² ≤ 2 |u - v|² + 2 |w - v|²`. -/
lemma pig_sqd_le_two (u v w : Pt) : sqd u w ≤ 2 * sqd u v + 2 * sqd w v := by
  unfold sqd
  nlinarith [sq_nonneg (u.1 + w.1 - 2 * v.1), sq_nonneg (u.2 + w.2 - 2 * v.2)]

/-- **Pigeonhole radius bound.**  Every covering of `Q` by 12 closed disks of radius `r` has
`26717 / 800000 ≤ r ^ 2`. -/
theorem pigeon_r (F : Fin 12 → Pt) (r : ℝ) (h : Cover Q F r) : (26717 : ℝ) / 800000 ≤ r ^ 2 := by
  choose f hf using fun k : Fin 13 => h.2 (pigPts k) (pigPts_mem k)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h1 := hf a
  have h2 := hf b
  rw [he] at h1
  have h3 := pig_sqd_le_two (pigPts a) (F (f b)) (pigPts b)
  have h4 := pigPts_sep a b hab
  linarith

end P12
