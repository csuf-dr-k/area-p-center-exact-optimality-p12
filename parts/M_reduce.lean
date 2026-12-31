/-!
# Reduction of the lower bound (L) to the far-field statement (FF); conditional main theorem

Hand-written, 2026-12-11; adapted from `Research/ExactOptimalityP11/parts/M_reduce.lean` and
`Research/ExactOptimalityP11/parts/K_main.lean` (own earlier code; those reuse p = 9 / p = 10 / Qinghua).
For a covering `Cover Q F r` with `r < R12`:

* **projection**: clamping the centers to `Q` keeps the covering (`clamp01`, `proj`, `proj_mem`, `sqd_proj_le`, copied
  from p = 11, which copies `Research/ExactOptimalityP9/parts/I_reduce.lean:37-68`);
* **anchor labeling**: the ten handoff anchors (`data/anchors.json`, numerators over `10000`) are pairwise at squared
  distance `≥ 17/100 > 4 r²`, so ten distinct centers cover them; after relabeling, center `k < 10` covers anchor `k`
  and the two remaining centers get the free labels `10`, `11` (`LCover`);
* **K4 normalization**: the anchor set is invariant exactly under the diagonal swap `(x, y) ↦ (y, x)` and the
  antidiagonal reflection `(x, y) ↦ (1 - y, 1 - x)` (and their product, the central inversion), with the relabelings
  `pT`, `pA` (kernel-checked); so the free center `10` can be put in the triangle `y ≤ x`, `x + y ≤ 1`;
* **near field**: `FarField` asserts that every such normalized labeled covering with `r < R12` is, after one of
  the eight symmetries of the square and a surjective relabeling, in the near-field box `NB`; there `NF` gives
  `t* ≤ r²`.

`L_of_FF : FarField → LowerBound` and `FF_of_L : LowerBound → FarField`, so `FarField` is exactly the remaining gap.
The main theorem is proved here only **conditionally** on `FarField` (an explicit hypothesis, not an axiom).

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P12

/-! ## The lower bound and its consequences (from (U), (N1)) -/

/-- **(L)** Every twelve-disk covering of `Q` (centers unrestricted) has radius at least `R12`. -/
def LowerBound : Prop := ∀ (F : Fin 12 → Pt) (r : ℝ), Cover Q F r → R12 ≤ r

/-- (U) and (L) give `rho 12 Q = R12`. -/
theorem rho_eq_of_L (hL : LowerBound) : rho 12 Q = R12 := by
  refine le_antisymm rho_le ?_
  obtain ⟨F, hF, hc⟩ := U
  exact le_csInf ⟨R12, F, hF, hc⟩ (fun r ⟨G, _, hG⟩ => hL G r hG)

/-- (U) and (L) give: `R12` is the least radius of a twelve-disk covering of `Q` (centers unrestricted). -/
theorem isLeast_of_L (hL : LowerBound) : IsLeast {r : ℝ | ∃ F : Fin 12 → Pt, Cover Q F r} R12 := by
  obtain ⟨F, -, hc⟩ := U
  exact ⟨⟨F, hc⟩, fun r ⟨G, hG⟩ => hL G r hG⟩

/-- (N2): with (L), no finite subset of `Q` attains the 12-center radius of `Q`. -/
theorem N2_of_L (hL : LowerBound) (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) :
    rho 12 (V : Set Pt) < rho 12 Q := by
  rw [rho_eq_of_L hL]
  exact N1 V hV

/-! ## Projection onto the square (copied from `Research/ExactOptimalityP11/parts/M_reduce.lean`) -/

/-- Clamp a coordinate to `[0,1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clamp01_sq_le (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - clamp01 t) ^ 2 ≤ (x - t) ^ 2 := by
  unfold clamp01
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]
      nlinarith
  · rw [min_eq_right h1]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith

/-- Projection of a point onto `Q`. -/
noncomputable def proj (c : Pt) : Pt := (clamp01 c.1, clamp01 c.2)

theorem proj_mem (c : Pt) : proj c ∈ Q :=
  ⟨(clamp01_mem _).1, (clamp01_mem _).2, (clamp01_mem _).1, (clamp01_mem _).2⟩

theorem sqd_proj_le (x c : Pt) (hx : x ∈ Q) : sqd x (proj c) ≤ sqd x c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold sqd proj
  exact add_le_add (clamp01_sq_le _ _ h1 h2) (clamp01_sq_le _ _ h3 h4)

/-! ## Anchors -/

/-- The ten handoff anchors (labels `0 … 9`); the free labels `10`, `11` carry the unused value `(0, 0)`. -/
def anchorQ : Fin 12 → ℚ × ℚ :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (5805 / 10000, 1), (4195 / 10000, 0), (1, 5805 / 10000),
    (6483 / 10000, 3517 / 10000), (0, 4195 / 10000), (3517 / 10000, 6483 / 10000), (0, 0), (0, 0)]

/-- The anchors as points of the plane. -/
def anchor (k : Fin 12) : Pt := (((anchorQ k).1 : ℝ), ((anchorQ k).2 : ℝ))

theorem anchorQ_sep : ∀ i j : Fin 12, i.val < 10 → j.val < 10 → i ≠ j →
    (17 / 100 : ℚ) ≤ ((anchorQ i).1 - (anchorQ j).1) ^ 2 + ((anchorQ i).2 - (anchorQ j).2) ^ 2 := by
  decide +kernel

theorem anchorQ_in : ∀ k : Fin 12,
    0 ≤ (anchorQ k).1 ∧ (anchorQ k).1 ≤ 1 ∧ 0 ≤ (anchorQ k).2 ∧ (anchorQ k).2 ≤ 1 := by
  decide +kernel

theorem anchor_sep (i j : Fin 12) (hi : i.val < 10) (hj : j.val < 10) (hij : i ≠ j) :
    (17 / 100 : ℝ) ≤ sqd (anchor i) (anchor j) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (anchorQ_sep i j hi hj hij)
  push_cast at h
  unfold sqd anchor
  exact h

theorem anchor_mem (k : Fin 12) : anchor k ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := anchorQ_in k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [anchor]
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

-- Reused from `Research/ExactOptimalityP9/parts/I_reduce.lean:103` (`same_disk`), via p = 11.
theorem same_disk (x y z : Pt) (B : ℝ) (hx : sqd x z ≤ B) (hy : sqd y z ≤ B) : sqd x y ≤ 4 * B := by
  unfold sqd at *
  nlinarith [sq_nonneg ((x.1 - z.1) + (y.1 - z.1)), sq_nonneg ((x.2 - z.2) + (y.2 - z.2))]

/-! ## Labeled coverings -/

/-- A labeled covering at radius `r`: centers in `Q`, covering `Q`, center `k` covering anchor `k` (`k < 10`). -/
structure LCover (r : ℝ) (G : Fin 12 → Pt) : Prop where
  nonneg : 0 ≤ r
  cov : ∀ x ∈ Q, ∃ i, sqd x (G i) ≤ r ^ 2
  anc : ∀ k : Fin 12, k.val < 10 → sqd (anchor k) (G k) ≤ r ^ 2
  memQ : ∀ i, G i ∈ Q

theorem LCover.cover {r : ℝ} {G : Fin 12 → Pt} (h : LCover r G) : Cover Q G r := ⟨h.nonneg, h.cov⟩

theorem card_anchored : (Finset.univ.filter (fun k : Fin 12 => k.val < 10)).card = 10 := by decide

/-- **Labeling.**  A covering at radius `r` with `4 r² < 17/100` (unrestricted centers) yields a labeled
covering by the projected centers. -/
theorem label (F : Fin 12 → Pt) (r : ℝ) (hr : 4 * r ^ 2 < 17 / 100) (hc : Cover Q F r) :
    ∃ G : Fin 12 → Pt, LCover r G := by
  classical
  have hc' : ∀ x ∈ Q, ∃ i, sqd x (proj (F i)) ≤ r ^ 2 := fun x hx => by
    obtain ⟨i, hi⟩ := hc.2 x hx
    exact ⟨i, le_trans (sqd_proj_le x (F i) hx) hi⟩
  have hsel : ∀ k : Fin 12, ∃ i, sqd (anchor k) (proj (F i)) ≤ r ^ 2 := fun k => hc' _ (anchor_mem k)
  choose σ hσ using hsel
  have hinj : ∀ i j : Fin 12, i.val < 10 → j.val < 10 → σ i = σ j → i = j := by
    intro i j hi hj hij
    by_contra hne
    have h1 := hσ i
    have h2 := hσ j
    rw [← hij] at h2
    have h3 := same_disk _ _ _ _ h1 h2
    have h4 := anchor_sep i j hi hj hne
    linarith
  set A : Finset (Fin 12) := (Finset.univ.filter (fun k : Fin 12 => k.val < 10)).image σ with hA
  have hAcard : A.card = 10 := by
    rw [hA, Finset.card_image_of_injOn, card_anchored]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact hinj i j hi hj hij
  have hBcard : Aᶜ.card = 2 := by
    rw [Finset.card_compl, hAcard, Fintype.card_fin]
  obtain ⟨e10, e11, -, hB⟩ := Finset.card_eq_two.mp hBcard
  refine ⟨fun k => if k.val < 10 then proj (F (σ k)) else if k = 10 then proj (F e10) else proj (F e11),
    hc.1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc' x hx
    by_cases hiA : i ∈ A
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiA
      have hk' : k.val < 10 := (Finset.mem_filter.mp hk).2
      exact ⟨k, by simp only [hk', ite_true]; exact hi⟩
    · have hiB : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
      rw [hB] at hiB
      rcases Finset.mem_insert.mp hiB with rfl | h
      · exact ⟨10, by simpa using hi⟩
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨11, by simpa using hi⟩
  · intro k hk
    simp only [hk, ite_true]
    exact hσ k
  · intro i
    split_ifs
    · exact proj_mem _
    · exact proj_mem _
    · exact proj_mem _

/-! ## The anchor stabilizer acting on labeled coverings -/

/-- Generic transfer of a labeled covering along an involutive isometry of the square (copied from
`Research/ExactOptimalityP11/parts/M_reduce.lean`, `lcover_map`; ten anchors here). -/
theorem lcover_map (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) (T : Pt → Pt) (π : Fin 12 → Fin 12)
    (hT : ∀ p q, sqd (T p) (T q) = sqd p q) (hTT : ∀ p, T (T p) = p) (hTQ : ∀ p ∈ Q, T p ∈ Q)
    (hππ : ∀ i, π (π i) = i) (hπa : ∀ k : Fin 12, k.val < 10 → (π k).val < 10)
    (hA : ∀ k : Fin 12, k.val < 10 → T (anchor (π k)) = anchor k) :
    LCover r (fun i => T (G (π i))) where
  nonneg := hG.nonneg
  cov := by
    intro x hx
    obtain ⟨i, hi⟩ := hG.cov (T x) (hTQ x hx)
    refine ⟨π i, ?_⟩
    show sqd x (T (G (π (π i)))) ≤ r ^ 2
    rw [hππ i]
    have h := hT x (T (G i))
    rw [hTT] at h
    rw [← h]
    exact hi
  anc := by
    intro k hk
    show sqd (anchor k) (T (G (π k))) ≤ r ^ 2
    rw [← hA k hk, hT]
    exact hG.anc _ (hπa k hk)
  memQ := fun i => hTQ _ (hG.memQ _)

/-- Diagonal reflection `(x, y) ↦ (y, x)`. -/
def swapP (p : Pt) : Pt := (p.2, p.1)
/-- Antidiagonal reflection `(x, y) ↦ (1 - y, 1 - x)`. -/
def antiP (p : Pt) : Pt := (1 - p.2, 1 - p.1)

/-- Relabelings of the anchors under `swapP` and `antiP`; free labels fixed. -/
def pT : Fin 12 → Fin 12 := ![0, 2, 1, 3, 6, 8, 4, 9, 5, 7, 10, 11]
def pA : Fin 12 → Fin 12 := ![3, 1, 2, 0, 8, 6, 5, 7, 4, 9, 10, 11]

theorem pT_inv : ∀ i, pT (pT i) = i := by decide
theorem pA_inv : ∀ i, pA (pA i) = i := by decide
theorem pT_anc : ∀ k : Fin 12, k.val < 10 → (pT k).val < 10 := by decide
theorem pA_anc : ∀ k : Fin 12, k.val < 10 → (pA k).val < 10 := by decide

/-- The anchor set is invariant under the swap (exact). -/
theorem pT_anchorQ : ∀ k : Fin 12, k.val < 10 → anchorQ (pT k) = ((anchorQ k).2, (anchorQ k).1) := by
  decide +kernel
/-- The anchor set is invariant under the antidiagonal reflection (exact). -/
theorem pA_anchorQ : ∀ k : Fin 12, k.val < 10 →
    anchorQ (pA k) = (1 - (anchorQ k).2, 1 - (anchorQ k).1) := by
  decide +kernel

theorem lcover_swap (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) :
    LCover r (fun i => swapP (G (pT i))) :=
  lcover_map r G hG swapP pT (fun p q => by unfold sqd swapP; ring) (fun p => by unfold swapP; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨h3, h4, h1, h2⟩)
    pT_inv pT_anc
    (fun k hk => by
      unfold anchor
      rw [pT_anchorQ k hk]
      unfold swapP
      rfl)

theorem lcover_anti (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) :
    LCover r (fun i => antiP (G (pA i))) :=
  lcover_map r G hG antiP pA (fun p q => by unfold sqd antiP; ring) (fun p => by unfold antiP; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      exact ⟨by unfold antiP; dsimp only; linarith, by unfold antiP; dsimp only; linarith,
        by unfold antiP; dsimp only; linarith, by unfold antiP; dsimp only; linarith⟩)
    pA_inv pA_anc
    (fun k hk => by
      unfold anchor
      rw [pA_anchorQ k hk]
      unfold antiP
      push_cast
      ring_nf)

/-- **K4 normalization.**  Every labeled covering has an image under the anchor stabilizer (with the induced
relabeling) whose free center `10` lies in the triangle `y ≤ x`, `x + y ≤ 1`. -/
theorem normalize (r : ℝ) (G : Fin 12 → Pt) (hG : LCover r G) :
    ∃ G' : Fin 12 → Pt, LCover r G' ∧ (G' 10).2 ≤ (G' 10).1 ∧ (G' 10).1 + (G' 10).2 ≤ 1 := by
  have eT : pT 10 = 10 := by decide
  have eA : pA 10 = 10 := by decide
  obtain ⟨G1, h1, hy1⟩ : ∃ G1 : Fin 12 → Pt, LCover r G1 ∧ (G1 10).2 ≤ (G1 10).1 := by
    by_cases h : (G 10).2 ≤ (G 10).1
    · exact ⟨G, hG, h⟩
    · refine ⟨_, lcover_swap r G hG, ?_⟩
      show (swapP (G (pT 10))).2 ≤ (swapP (G (pT 10))).1
      rw [eT]
      unfold swapP
      dsimp only
      linarith
  by_cases h : (G1 10).1 + (G1 10).2 ≤ 1
  · exact ⟨G1, h1, hy1, h⟩
  · refine ⟨_, lcover_anti r G1 h1, ?_, ?_⟩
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

/-! ## The eight symmetries of the square -/

/-- The symmetries of the square: identity, `x ↦ 1 - x`, `y ↦ 1 - y`, inversion, swap, the two quarter turns and
the antidiagonal reflection. -/
def symm (t : Fin 8) (p : Pt) : Pt :=
  ![p, (1 - p.1, p.2), (p.1, 1 - p.2), (1 - p.1, 1 - p.2), (p.2, p.1), (1 - p.2, p.1), (p.2, 1 - p.1),
    (1 - p.2, 1 - p.1)] t

/-- Inverse symmetry index (the quarter turns `5`, `6` are inverse to each other). -/
def symInv : Fin 8 → Fin 8 := ![0, 1, 2, 3, 4, 6, 5, 7]

theorem symm_sqd (t : Fin 8) (p q : Pt) : sqd (symm t p) (symm t q) = sqd p q := by
  fin_cases t <;> simp [symm, sqd] <;> ring

theorem symm_inv (t : Fin 8) (p : Pt) : symm t (symm (symInv t) p) = p := by
  fin_cases t <;> simp [symm, symInv]

theorem symm_mem (t : Fin 8) (p : Pt) (hp : p ∈ Q) : symm t p ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  fin_cases t <;> simp only [symm, Q, Set.mem_ofPred_eq] <;> simp <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A symmetry of the square with a surjective relabeling keeps a covering of `Q`. -/
theorem cover_symm (G : Fin 12 → Pt) (r : ℝ) (hc : Cover Q G r) (t : Fin 8) (π : Fin 12 → Fin 12)
    (hπ : Function.Surjective π) : Cover Q (fun i => symm t (G (π i))) r := by
  refine ⟨hc.1, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hc.2 (symm (symInv t) x) (symm_mem _ _ hx)
  obtain ⟨i, rfl⟩ := hπ j
  refine ⟨i, ?_⟩
  have h := symm_sqd t (symm (symInv t) x) (G (π i))
  rw [symm_inv] at h
  show sqd x (symm t (G (π i))) ≤ r ^ 2
  rw [h]
  exact hj

/-! ## The far-field statement and the reduction -/

/-- **(FF)** The far-field statement: every labeled covering at radius `r < R12` whose free center `10` is
normalized (`y ≤ x`, `x + y ≤ 1`) is, after one of the eight symmetries of the square and a surjective relabeling,
in the near-field box `NB` (half-width `1/96` around the dyadic candidate centers, handoff labels). -/
def FarField : Prop :=
  ∀ (r : ℝ) (G : Fin 12 → Pt), LCover r G → r < R12 → (G 10).2 ≤ (G 10).1 → (G 10).1 + (G 10).2 ≤ 1 →
    ∃ (t : Fin 8) (π : Fin 12 → Fin 12), Function.Surjective π ∧ (fun i => symm t (G (π i))) ∈ NB

/-- **Reduction.**  The far-field statement implies the lower bound (L). -/
theorem L_of_FF (hFF : FarField) : LowerBound := by
  intro F r hc
  by_contra hlt0
  have hlt : r < R12 := not_le.mp hlt0
  have hr0 : 0 ≤ r := hc.1
  have hR := R12_bracket.2
  have hr : 4 * r ^ 2 < 17 / 100 := by nlinarith
  obtain ⟨G, hG⟩ := label F r hr hc
  obtain ⟨G', hG', h1, h2⟩ := normalize r G hG
  obtain ⟨t, π, hπ, hNB⟩ := hFF r G' hG' hlt h1 h2
  have hrt : rt ≤ r ^ 2 := NF _ hNB r (cover_symm G' r hG'.cover t π hπ)
  have hle : R12 ≤ r := by
    have e : R12 = Real.sqrt rt := rfl
    rw [e, ← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hrt
  linarith

/-- Conversely (L) implies (FF) (vacuously): `FarField` is exactly the remaining gap. -/
theorem FF_of_L (hL : LowerBound) : FarField := by
  intro r G hG hr _ _
  exact absurd (hL G r hG.cover) (not_le.mpr hr)

theorem FF_iff_L : FarField ↔ LowerBound := ⟨L_of_FF, FF_of_L⟩

/-- **Conditional main theorem.**  The far-field statement (FF) gives the exact value `rho 12 Q = R12`, that `R12`
is the least radius of a twelve-disk covering of `Q` (centers unrestricted), and finite non-attainment (N2). -/
theorem main_of_FF (hFF : FarField) :
    rho 12 Q = R12 ∧ IsLeast {r : ℝ | ∃ F : Fin 12 → Pt, Cover Q F r} R12 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 12 (V : Set Pt) < rho 12 Q :=
  ⟨rho_eq_of_L (L_of_FF hFF), isLeast_of_L (L_of_FF hFF), N2_of_L (L_of_FF hFF)⟩

end P12
