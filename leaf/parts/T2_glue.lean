/-!
# Far-field tree (p = 12): goal, normalization with ordered free centers, and the reduction

* `NGoal`: the conclusion of `FarField` (`parts/M_reduce.lean`): after one of the eight symmetries of the square and
  a surjective relabeling, the covering lies in the near-field box `NB` of `NF`.
* `normalizeO`: the K4 normalization `normalize` of `parts/M_reduce.lean`, preceded by an exchange of the free
  labels `10`, `11` so that free center `10` is not nearer the center of the square than free center `11` (the
  symmetries `swapP`, `antiP` fix the center, so the order survives).
* `FarFieldO`: `FarField` with this order as an extra hypothesis; `L_of_FFO : FarFieldO → LowerBound` (as `L_of_FF`).
* `sq_lt_THq`: `r < R12` gives `r² < THq = 0.0409155354`.

Design after the p = 11 glue (`Research/ExactOptimalityP11/leaf/parts/T2_glue.lean`, `T1_tree.lean`, own code):
`ctr`, `tboxLE`, `tboxLE_sound`, `tinB_mono` and `two_of_three` (free labels `10`, `11` here) are copies;
`normalizeO`, `FarFieldO`, `L_of_FFO`, `sq_lt_THq` are adapted to the ten anchors and the K4 normalization of
p = 12.  Own code (2026-12-17).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P12

/-- The center of the square. -/
noncomputable def ctr : Pt := (1 / 2, 1 / 2)

/-- The far-field goal: the conclusion of `FarField`. -/
def NGoal (G : Fin 12 → Pt) : Prop :=
  ∃ (t : Fin 8) (π : Fin 12 → Fin 12), Function.Surjective π ∧ (fun i => symm t (G (π i))) ∈ NB

/-! ## Box containment (copies of p = 11 `leaf/parts/T1_tree.lean`, `tboxLE`, `tboxLE_sound`, `tinB_mono`) -/

def tboxLE : List (ℚ × ℚ) → List (ℚ × ℚ) → Bool
  | [], [] => true
  | a :: as, b :: bs => (decide (b.1 ≤ a.1) && decide (a.2 ≤ b.2)) && tboxLE as bs
  | _, _ => false

theorem tboxLE_sound : ∀ (A B : List (ℚ × ℚ)), tboxLE A B = true →
    ∀ i, (B.getD i (0, 0)).1 ≤ (A.getD i (0, 0)).1 ∧ (A.getD i (0, 0)).2 ≤ (B.getD i (0, 0)).2
  | [], [], _, i => by simp
  | a :: as, b :: bs, h, i => by
    simp only [tboxLE, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ n => simpa using tboxLE_sound as bs h.2 n
  | [], _ :: _, h, _ => by simp [tboxLE] at h
  | _ :: _, [], h, _ => by simp [tboxLE] at h

theorem tinB_mono (A B : List (ℚ × ℚ)) (h : tboxLE A B = true) (x : ℕ → ℝ) (hx : InB A x) : InB B x := by
  intro i
  obtain ⟨h1, h2⟩ := tboxLE_sound A B h i
  have h1' : ((B.getD i (0, 0)).1 : ℝ) ≤ ((A.getD i (0, 0)).1 : ℝ) := by exact_mod_cast h1
  have h2' : ((A.getD i (0, 0)).2 : ℝ) ≤ ((B.getD i (0, 0)).2 : ℝ) := by exact_mod_cast h2
  exact ⟨h1'.trans (hx i).1, (hx i).2.trans h2'⟩

lemma two_of_three (a b c : Fin 12) (ha : a.val = 10 ∨ a.val = 11) (hb : b.val = 10 ∨ b.val = 11)
    (hc : c.val = 10 ∨ c.val = 11) : a = b ∨ a = c ∨ b = c := by
  simp only [Fin.ext_iff]
  omega

/-! ## Normalization with ordered free centers -/

/-- Exchange of the free labels `10`, `11`. -/
def sw1011 : Fin 12 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]

theorem sw1011_inv : ∀ i, sw1011 (sw1011 i) = i := by decide
theorem sw1011_anc : ∀ k : Fin 12, k.val < 10 → (sw1011 k).val < 10 := by decide
theorem sw1011_fix : ∀ k : Fin 12, k.val < 10 → sw1011 k = k := by decide

theorem lcover_sw (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) : LCover r (fun i => id (G (sw1011 i))) :=
  lcover_map r G hG id sw1011 (fun _ _ => rfl) (fun _ => rfl) (fun _ hp => hp) sw1011_inv sw1011_anc
    (fun k hk => by rw [sw1011_fix k hk]; rfl)

/-- **Normalization.**  Every labeled covering has an image under the anchor stabilizer and an exchange of the
free labels whose free center `10` satisfies `y ≤ x`, `x + y ≤ 1` and is not nearer the center of the square than
free center `11`. -/
theorem normalizeO (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) :
    ∃ G' : Fin 12 → Pt, LCover r G' ∧ (G' 10).2 ≤ (G' 10).1 ∧ (G' 10).1 + (G' 10).2 ≤ 1 ∧
      sqd (G' 11) ctr ≤ sqd (G' 10) ctr := by
  have eT : pT 10 = 10 := by decide
  have eA : pA 10 = 10 := by decide
  have eT' : pT 11 = 11 := by decide
  have eA' : pA 11 = 11 := by decide
  have eS : sw1011 10 = 11 := by decide
  have eS' : sw1011 11 = 10 := by decide
  have cT : ∀ p, sqd (swapP p) ctr = sqd p ctr := fun p => by unfold sqd swapP ctr; ring
  have cA : ∀ p, sqd (antiP p) ctr = sqd p ctr := fun p => by unfold sqd antiP ctr; ring
  obtain ⟨G0, h0, o0⟩ : ∃ G0 : Fin 12 → Pt, LCover r G0 ∧ sqd (G0 11) ctr ≤ sqd (G0 10) ctr := by
    by_cases h : sqd (G 11) ctr ≤ sqd (G 10) ctr
    · exact ⟨G, hG, h⟩
    · refine ⟨_, lcover_sw r G hG, ?_⟩
      show sqd (id (G (sw1011 11))) ctr ≤ sqd (id (G (sw1011 10))) ctr
      rw [eS', eS]
      exact le_of_lt (not_le.mp h)
  obtain ⟨G1, h1, hy1, o1⟩ : ∃ G1 : Fin 12 → Pt, LCover r G1 ∧ (G1 10).2 ≤ (G1 10).1 ∧
      sqd (G1 11) ctr ≤ sqd (G1 10) ctr := by
    by_cases h : (G0 10).2 ≤ (G0 10).1
    · exact ⟨G0, h0, h, o0⟩
    · refine ⟨_, lcover_swap r G0 h0, ?_, ?_⟩
      · show (swapP (G0 (pT 10))).2 ≤ (swapP (G0 (pT 10))).1
        rw [eT]
        unfold swapP
        dsimp only
        linarith
      · show sqd (swapP (G0 (pT 11))) ctr ≤ sqd (swapP (G0 (pT 10))) ctr
        rw [eT, eT', cT, cT]
        exact o0
  by_cases h : (G1 10).1 + (G1 10).2 ≤ 1
  · exact ⟨G1, h1, hy1, h, o1⟩
  · refine ⟨_, lcover_anti r G1 h1, ?_, ?_, ?_⟩
    · show (antiP (G1 (pA 10))).2 ≤ (antiP (G1 (pA 10))).1
      rw [eA]
      unfold antiP
      dsimp only
      linarith
    · show (antiP (G1 (pA 10))).1 + (antiP (G1 (pA 10))).2 ≤ 1
      rw [eA]
      unfold antiP
      dsimp only
      linarith
    · show sqd (antiP (G1 (pA 11))) ctr ≤ sqd (antiP (G1 (pA 10))) ctr
      rw [eA, eA', cA, cA]
      exact o1

/-! ## The ordered far-field statement and the reduction -/

/-- **(FFO)** `FarField` for coverings whose free center `10` is not nearer the center of the square than free
center `11`. -/
def FarFieldO : Prop :=
  ∀ (r : ℝ) (G : Fin 12 → Pt), LCover r G → r < R12 → (G 10).2 ≤ (G 10).1 → (G 10).1 + (G 10).2 ≤ 1 →
    sqd (G 11) ctr ≤ sqd (G 10) ctr → NGoal G

/-- **Reduction.**  (FFO) implies the lower bound (L) (`L_of_FF` with `normalizeO` in place of `normalize`). -/
theorem L_of_FFO (hFF : FarFieldO) : LowerBound := by
  intro F r hc
  by_contra hlt0
  have hlt : r < R12 := not_le.mp hlt0
  have hr0 : 0 ≤ r := hc.1
  have hR := R12_bracket.2
  have hr : 4 * r ^ 2 < 17 / 100 := by nlinarith
  obtain ⟨G, hG⟩ := label F r hr hc
  obtain ⟨G', hG', h1, h2, h3⟩ := normalizeO r G hG
  obtain ⟨t, π, hπ, hNB⟩ := hFF r G' hG' hlt h1 h2 h3
  have hrt : rt ≤ r ^ 2 := NF _ hNB r (cover_symm G' r hG'.cover t π hπ)
  have hle : R12 ≤ r := by
    have e : R12 = Real.sqrt rt := rfl
    rw [e, ← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hrt
  linarith

/-- `r < R12` gives `r² < THq`. -/
lemma sq_lt_THq {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R12) : r ^ 2 < 409155354 / 10000000000 := by
  have hq := lt_trans hr R12_bracket.2
  have h2 : r ^ 2 < (20227588920818008038 / 10 ^ 20 : ℝ) ^ 2 := by nlinarith
  have h3 : (20227588920818008038 / 10 ^ 20 : ℝ) ^ 2 < 409155354 / 10000000000 := by norm_num
  linarith

end P12
