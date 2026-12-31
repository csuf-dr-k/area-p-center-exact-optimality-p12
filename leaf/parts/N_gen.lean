/-!
# Wide near field (step S0007): generic layer

* `chkT`: a verified adaptive-bisection checker for the interval evaluator `PE` (own code, 2026-12-12).
  A split tree `STree` bisects one variable of a rational box at its midpoint; at every leaf one of a list
  of expressions must have a positive interval lower bound.  `chkT_sound`: at every point of the root box
  one of the expressions is positive.
* Limit coverage, chord ends on the sides of `Q`, and the lens tips of two circles of equal radius.
  Adapted from `Research/ExactOptimalityP10/parts/D_side.lean` (`limit_cover`, `chord_top`, `circ_upper`)
  and `Research/ExactOptimalityP10/P10F.lean` (`sqDist_mv`, `continuous_sqDist_mv`; the moved point `mv` is the
  identical `P11.mv` of p = 11 `parts/K_fin.lean`): `Point`/`sqDist` become `Pt`/`sqd`, the finite family of centers is `G : Fin 12 → Pt`, the tip direction carries a sign
  `σ` (`σ ^ 2 = 1`) so that both tips are covered, and limit coverage is stated for `Cover Q G r`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/parts/N_gen.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

open Filter Topology

/-! ## Verified bisection checker -/

/-- Split trees: `node k l r` bisects variable `k` of the current box at its midpoint. -/
inductive STree : Type
  | leaf : STree
  | node : ℕ → STree → STree → STree
  deriving Inhabited

/-- Midpoint of variable `k` of a rational box. -/
def bmid (B : List (ℚ × ℚ)) (k : ℕ) : ℚ := ((B.getD k (0, 0)).1 + (B.getD k (0, 0)).2) / 2

/-- Lower half of the box in variable `k`. -/
def bLo (B : List (ℚ × ℚ)) (k : ℕ) : List (ℚ × ℚ) := B.set k ((B.getD k (0, 0)).1, bmid B k)

/-- Upper half of the box in variable `k`. -/
def bHi (B : List (ℚ × ℚ)) (k : ℕ) : List (ℚ × ℚ) := B.set k (bmid B k, (B.getD k (0, 0)).2)

/-- Some expression of the list is certified positive on the box. -/
def anyPos (B : List (ℚ × ℚ)) : List PE → Bool
  | [] => false
  | e :: es => e.posB B || anyPos B es

/-- The tree check: every leaf box certifies some expression of `es` positive. -/
def chkT (es : List PE) : STree → List (ℚ × ℚ) → Bool
  | .leaf, B => anyPos B es
  | .node k l r, B => chkT es l (bLo B k) && chkT es r (bHi B k)

lemma getD_set_pair (B : List (ℚ × ℚ)) (k i : ℕ) (p : ℚ × ℚ) :
    (B.set k p).getD i (0, 0) = if k = i ∧ k < B.length then p else B.getD i (0, 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h1 : k = i
  · subst h1
    by_cases h2 : k < B.length
    · simp [h2]
    · simp [h2]
  · simp [h1]

lemma inB_lo (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (k : ℕ) (hB : InB B x) (hk : x k ≤ (bmid B k : ℝ)) :
    InB (bLo B k) x := by
  intro i
  unfold bLo
  rw [getD_set_pair]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    exact ⟨(hB k).1, hk⟩
  · exact hB i

lemma inB_hi (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (k : ℕ) (hB : InB B x) (hk : (bmid B k : ℝ) ≤ x k) :
    InB (bHi B k) x := by
  intro i
  unfold bHi
  rw [getD_set_pair]
  split_ifs with h
  · obtain ⟨rfl, -⟩ := h
    exact ⟨hk, (hB k).2⟩
  · exact hB i

theorem anyPos_sound (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x) :
    ∀ es : List PE, anyPos B es = true → ∃ e ∈ es, 0 < e.ev x
  | [], h => by simp [anyPos] at h
  | e :: es, h => by
    simp only [anyPos, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self .., PE.posB_sound B x hB e h⟩
    · obtain ⟨e', he', hp⟩ := anyPos_sound B x hB es h
      exact ⟨e', List.mem_cons_of_mem _ he', hp⟩

/-- **Soundness of the bisection checker.** -/
theorem chkT_sound (es : List PE) :
    ∀ (t : STree) (B : List (ℚ × ℚ)) (x : ℕ → ℝ), InB B x → chkT es t B = true → ∃ e ∈ es, 0 < e.ev x
  | .leaf, B, x, hB, h => anyPos_sound B x hB es h
  | .node k l r, B, x, hB, h => by
    simp only [chkT, Bool.and_eq_true] at h
    rcases le_total (x k) (bmid B k : ℝ) with hk | hk
    · exact chkT_sound es l _ x (inB_lo B x k hB hk) h.1
    · exact chkT_sound es r _ x (inB_hi B x k hB hk) h.2

/-- Two-expression form used by the lens-tip certificates. -/
theorem chkT_two (a b : PE) (t : STree) (B : List (ℚ × ℚ)) (x : ℕ → ℝ) (hB : InB B x)
    (h : chkT [a, b] t B = true) : 0 < a.ev x ∨ 0 < b.ev x := by
  obtain ⟨e, he, hp⟩ := chkT_sound [a, b] t B x hB h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Or.inl hp
  · exact Or.inr hp

/-- Positivity at a point of a box from a kernel check. -/
lemma pe_pos {B : List (ℚ × ℚ)} {x : ℕ → ℝ} (hB : InB B x) (e : PE) {v : ℝ} (hv : e.ev x = v)
    (hc : e.posB B = true) : 0 < v :=
  hv ▸ PE.posB_sound B x hB e hc

/-- Nonnegativity at a point of a box from a kernel check. -/
lemma pe_nn {B : List (ℚ × ℚ)} {x : ℕ → ℝ} (hB : InB B x) (e : PE) {v : ℝ} (hv : e.ev x = v)
    (hc : e.nonnegB B = true) : 0 ≤ v :=
  hv ▸ PE.nonnegB_sound B x hB e hc

/-! ## Moved points and limit coverage -/

-- The moved point `mv f u t = (f.1 + t * u.1, f.2 + t * u.2)` is `P11.mv` of `parts/K_fin.lean:15` (reused,
-- identical to `mv` of Research/ExactOptimalityP10/P10F.lean:224 up to `Point` → `Pt`).

-- Reused from Research/ExactOptimalityP10/P10F.lean:226 (sqDist_mv), `sqDist` → `sqd`.
theorem sqd_mv (z v w : Pt) (t : ℝ) :
    sqd (mv z v t) w = sqd z w + t * (2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
      t * (v.1 ^ 2 + v.2 ^ 2)) := by
  unfold sqd mv; ring

-- Reused from Research/ExactOptimalityP10/P10F.lean:231 (continuous_sqDist_mv), `sqDist` → `sqd`.
theorem continuous_sqd_mv (z v w : Pt) : Continuous fun t : ℝ => sqd (mv z v t) w := by
  unfold sqd mv; fun_prop

/-- A strict inequality at `P` persists for the moved points `P + ε v`, `ε ↓ 0`. -/
theorem far_of_lt (P v c : Pt) (s : ℝ) (h : s < sqd P c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  have hcont := (continuous_sqd_mv P v c).continuousAt (x := 0)
  have h0 : s < sqd (mv P v 0) c := by simpa [mv] using h
  exact (continuousAt_const.eventually_lt hcont h0).filter_mono nhdsWithin_le_nhds

/-- Leaving a closed disk: from a point not inside the open disk, moving in a direction that does not
point into the disk leaves the closed disk at once. -/
theorem far_of_exit (P v c : Pt) (s : ℝ) (h : s ≤ sqd P c)
    (hd : 0 ≤ (P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) (hv : 0 < v.1 ^ 2 + v.2 ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  apply eventually_nhdsWithin_of_forall
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [sqd_mv]
  have h2 : 0 < 2 * ((P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) + ε * (v.1 ^ 2 + v.2 ^ 2) := by
    nlinarith [mul_pos hε' hv]
  nlinarith [mul_pos hε' h2]

/-- A coordinate stays in `[0, 1]` for small moves, if it is interior or moves inward. -/
theorem ev_unit (c d : ℝ) (h0 : 0 < c ∨ (c = 0 ∧ 0 ≤ d)) (h1 : c < 1 ∨ (c = 1 ∧ d ≤ 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d ∧ c + ε * d ≤ 1 := by
  have hc : Continuous fun ε : ℝ => c + ε * d := by fun_prop
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d := by
    rcases h0 with h | ⟨rfl, hd⟩
    · have h' : (fun _ : ℝ => (0 : ℝ)) 0 < (fun ε : ℝ => c + ε * d) 0 := by simpa using h
      exact ((continuousAt_const.eventually_lt hc.continuousAt h').filter_mono
        nhdsWithin_le_nhds).mono fun ε hε => hε.le
    · exact eventually_nhdsWithin_of_forall fun ε hε => by
        have : (0 : ℝ) < ε := hε
        nlinarith
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * d ≤ 1 := by
    rcases h1 with h | ⟨rfl, hd⟩
    · have h' : (fun ε : ℝ => c + ε * d) 0 < (fun _ : ℝ => (1 : ℝ)) 0 := by simpa using h
      exact ((hc.continuousAt.eventually_lt continuousAt_const h').filter_mono
        nhdsWithin_le_nhds).mono fun ε hε => hε.le
    · exact eventually_nhdsWithin_of_forall fun ε hε => by
        have : (0 : ℝ) < ε := hε
        nlinarith
  exact e0.and e1

/-- Moved points stay in `Q` when both coordinates do. -/
theorem evQ (P v : Pt) (h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ P.1 + ε * v.1 ∧ P.1 + ε * v.1 ≤ 1)
    (h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ P.2 + ε * v.2 ∧ P.2 + ε * v.2 ≤ 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), mv P v ε ∈ Q := by
  filter_upwards [h1, h2] with ε a b
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- **Limit coverage** (adapted from `limit_cover`, `Research/ExactOptimalityP10/parts/D_side.lean:46`).
If the moved points `P + ε v` lie in `Q` and, for small `ε > 0`, avoid every closed disk except the one
of center `G k`, then `P` lies in that disk. -/
theorem forced {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (P v : Pt) (k : Fin 12)
    (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), mv P v ε ∈ Q)
    (hfar : ∀ m, m ≠ k → ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv P v ε) (G m)) :
    sqd P (G k) ≤ r ^ 2 := by
  by_contra hne
  have hne' : r ^ 2 < sqd P (G k) := lt_of_not_ge hne
  have hall : ∀ m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv P v ε) (G m) := by
    intro m
    by_cases hm : m = k
    · subst hm; exact far_of_lt P v (G m) _ hne'
    · exact hfar m hm
  obtain ⟨ε, hεQ, hεf⟩ := (hQ.and (Filter.eventually_all.2 hall)).exists
  obtain ⟨m, hm⟩ := hc.2 _ hεQ
  exact absurd hm (not_le.mpr (hεf m))

/-- A point of `Q` that only the disk of `G k` can reach is covered by it. -/
theorem owner_of_sep {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (P : Pt) (hP : P ∈ Q) (k : Fin 12)
    (hsep : ∀ m, m ≠ k → r ^ 2 < sqd P (G m)) : sqd P (G k) ≤ r ^ 2 := by
  obtain ⟨m, hm⟩ := hc.2 P hP
  by_cases h : m = k
  · rwa [h] at hm
  · exact absurd hm (not_le.mpr (hsep m h))

/-! ## Chord ends on the sides of the square -/

/-- Right end of the chord cut by a disk on the horizontal line `y = Y0` (adapted from `chord_top`,
`Research/ExactOptimalityP10/parts/D_side.lean:113`). -/
theorem chord_end_h (r Y0 t : ℝ) (c : Pt) (ht : sqd (t, Y0) c ≤ r ^ 2) :
    ∃ E : ℝ, t ≤ E ∧ c.1 ≤ E ∧ (E - c.1) ^ 2 = r ^ 2 - (Y0 - c.2) ^ 2 ∧ sqd (E, Y0) c = r ^ 2 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (E, Y0) (1, 0) ε) c := by
  unfold sqd at ht
  simp only at ht
  have harg : (t - c.1) ^ 2 ≤ r ^ 2 - (Y0 - c.2) ^ 2 := by linarith
  set w := Real.sqrt (r ^ 2 - (Y0 - c.2) ^ 2) with hw
  have hw2 : w ^ 2 = r ^ 2 - (Y0 - c.2) ^ 2 := Real.sq_sqrt (le_trans (sq_nonneg _) harg)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have htw : |t - c.1| ≤ w := Real.abs_le_sqrt harg
  have hsq : sqd (c.1 + w, Y0) c = r ^ 2 := by unfold sqd; simp only; nlinarith
  refine ⟨c.1 + w, by linarith [le_abs_self (t - c.1)], by linarith, by ring_nf; linarith, hsq, ?_⟩
  apply far_of_exit _ _ _ _ hsq.ge
  · simp only; nlinarith
  · norm_num

/-- Upper end of the chord cut by a disk on the vertical line `x = X0`. -/
theorem chord_end_v (r X0 t : ℝ) (c : Pt) (ht : sqd (X0, t) c ≤ r ^ 2) :
    ∃ E : ℝ, t ≤ E ∧ c.2 ≤ E ∧ (E - c.2) ^ 2 = r ^ 2 - (X0 - c.1) ^ 2 ∧ sqd (X0, E) c = r ^ 2 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (X0, E) (0, 1) ε) c := by
  unfold sqd at ht
  simp only at ht
  have harg : (t - c.2) ^ 2 ≤ r ^ 2 - (X0 - c.1) ^ 2 := by linarith
  set w := Real.sqrt (r ^ 2 - (X0 - c.1) ^ 2) with hw
  have hw2 : w ^ 2 = r ^ 2 - (X0 - c.1) ^ 2 := Real.sq_sqrt (le_trans (sq_nonneg _) harg)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have htw : |t - c.2| ≤ w := Real.abs_le_sqrt harg
  have hsq : sqd (X0, c.2 + w) c = r ^ 2 := by unfold sqd; simp only; nlinarith
  refine ⟨c.2 + w, by linarith [le_abs_self (t - c.2)], by linarith, by ring_nf; linarith, hsq, ?_⟩
  apply far_of_exit _ _ _ _ hsq.ge
  · simp only; nlinarith
  · norm_num

/-- Chord-end bound: `E - c ≤ W` when `(E - c)² = r² - δ²`, `r² < T` and `T - W² ≤ δ²`. -/
lemma end_le (E c δ2 r T W : ℝ) (hw : (E - c) ^ 2 = r ^ 2 - δ2) (hc : c ≤ E) (hr : r ^ 2 < T)
    (hδ : 0 ≤ δ2 - (T - W ^ 2)) (hW : 0 ≤ W) : E - c ≤ W := by
  nlinarith

/-- **Side witness, horizontal side.**  The chord end `(E, Y0)` of the disk of `G k` is covered by the
disk of `G j` when no other disk reaches it. -/
theorem side_witness_h {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (Y0 : ℝ) (hY0 : Y0 = 0 ∨ Y0 = 1)
    (k j : Fin 12) (E : ℝ) (hE0 : 0 ≤ E) (hE1 : E < 1)
    (hexit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (E, Y0) (1, 0) ε) (G k))
    (hsep : ∀ m, m ≠ k → m ≠ j → r ^ 2 < sqd (E, Y0) (G m)) : sqd (E, Y0) (G j) ≤ r ^ 2 := by
  apply forced hc (E, Y0) (1, 0) j
  · apply evQ
    · refine ev_unit E 1 ?_ (Or.inl hE1)
      rcases lt_or_eq_of_le hE0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, zero_le_one⟩
    · refine ev_unit Y0 0 ?_ ?_
      · rcases hY0 with h | h
        · exact Or.inr ⟨h, le_rfl⟩
        · left; rw [h]; norm_num
      · rcases hY0 with h | h
        · left; rw [h]; norm_num
        · exact Or.inr ⟨h, le_rfl⟩
  · intro m hm
    by_cases hmk : m = k
    · subst hmk; exact hexit
    · exact far_of_lt _ _ _ _ (hsep m hmk hm)

/-- **Side witness, vertical side.** -/
theorem side_witness_v {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (X0 : ℝ) (hX0 : X0 = 0 ∨ X0 = 1)
    (k j : Fin 12) (E : ℝ) (hE0 : 0 ≤ E) (hE1 : E < 1)
    (hexit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (X0, E) (0, 1) ε) (G k))
    (hsep : ∀ m, m ≠ k → m ≠ j → r ^ 2 < sqd (X0, E) (G m)) : sqd (X0, E) (G j) ≤ r ^ 2 := by
  apply forced hc (X0, E) (0, 1) j
  · apply evQ
    · refine ev_unit X0 0 ?_ ?_
      · rcases hX0 with h | h
        · exact Or.inr ⟨h, le_rfl⟩
        · left; rw [h]; norm_num
      · rcases hX0 with h | h
        · left; rw [h]; norm_num
        · exact Or.inr ⟨h, le_rfl⟩
    · refine ev_unit E 1 ?_ (Or.inl hE1)
      rcases lt_or_eq_of_le hE0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, zero_le_one⟩
  · intro m hm
    by_cases hmk : m = k
    · subst hmk; exact hexit
    · exact far_of_lt _ _ _ _ (hsep m hmk hm)

/-! ## Lens tips -/

/-- Direction of the tip: `σ = 1` gives `(dy, -dx)`, `σ = -1` gives `(-dy, dx)`. -/
def tipN (σ : ℝ) (c c' : Pt) : Pt := (σ * (c'.2 - c.2), -(σ * (c'.1 - c.1)))

/-- The point `M + μ n` (`M` the midpoint of `c c'`, `n = tipN σ c c'`). -/
noncomputable def tipL (σ μ : ℝ) (c c' : Pt) : Pt :=
  ((c.1 + c'.1) / 2 + μ * (tipN σ c c').1, (c.2 + c'.2) / 2 + μ * (tipN σ c c').2)

/-- **Lens tips** (adapted from `circ_upper`, `Research/ExactOptimalityP10/parts/D_side.lean:126`).
Two circles of radius `r` whose centers are at distance `ℓ ≤ 2 r`, `ℓ > 0`, meet at `M + μ n` with
`μ ≥ 0`, `μ² ℓ² = r² - ℓ²/4`; moving further along `n` leaves both closed disks. -/
theorem lens_tip (r σ : ℝ) (hσ : σ ^ 2 = 1) (c c' : Pt)
    (hl0 : 0 < (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2)
    (hl : (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2 ≤ 4 * r ^ 2) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      μ ^ 2 * ((c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2) = r ^ 2 - ((c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2) / 4 ∧
      sqd (tipL σ μ c c') c = r ^ 2 ∧ sqd (tipL σ μ c c') c' = r ^ 2 ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (tipL σ μ c c') (tipN σ c c') ε) c) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv (tipL σ μ c c') (tipN σ c c') ε) c') := by
  set dx := c'.1 - c.1 with hdx
  set dy := c'.2 - c.2 with hdy
  set l2 := dx ^ 2 + dy ^ 2 with hl2d
  set μ := Real.sqrt (r ^ 2 / l2 - 1 / 4) with hμd
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hge : 0 ≤ r ^ 2 / l2 - 1 / 4 := by
    rw [sub_nonneg, le_div_iff₀ hl0]; linarith
  have hμ2 : μ ^ 2 = r ^ 2 / l2 - 1 / 4 := Real.sq_sqrt hge
  have hμl : μ ^ 2 * l2 = r ^ 2 - l2 / 4 := by rw [hμ2]; field_simp
  have hLc : sqd (tipL σ μ c c') c = r ^ 2 := by
    unfold sqd tipL tipN; simp only
    have e : ((c.1 + c'.1) / 2 + μ * (σ * (c'.2 - c.2)) - c.1) ^ 2 +
        ((c.2 + c'.2) / 2 + μ * -(σ * (c'.1 - c.1)) - c.2) ^ 2 = l2 / 4 + μ ^ 2 * σ ^ 2 * l2 := by
      simp only [l2, dx, dy]; ring
    rw [e, hσ]; linarith
  have hLc' : sqd (tipL σ μ c c') c' = r ^ 2 := by
    unfold sqd tipL tipN; simp only
    have e : ((c.1 + c'.1) / 2 + μ * (σ * (c'.2 - c.2)) - c'.1) ^ 2 +
        ((c.2 + c'.2) / 2 + μ * -(σ * (c'.1 - c.1)) - c'.2) ^ 2 = l2 / 4 + μ ^ 2 * σ ^ 2 * l2 := by
      simp only [l2, dx, dy]; ring
    rw [e, hσ]; linarith
  have hn : 0 < (tipN σ c c').1 ^ 2 + (tipN σ c c').2 ^ 2 := by
    unfold tipN; simp only
    have e : (σ * (c'.2 - c.2)) ^ 2 + (-(σ * (c'.1 - c.1))) ^ 2 = σ ^ 2 * l2 := by
      simp only [l2, dx, dy]; ring
    rw [e, hσ]; linarith
  refine ⟨μ, hμ0, hμl, hLc, hLc', ?_, ?_⟩
  · apply far_of_exit _ _ _ _ hLc.ge _ hn
    unfold tipL tipN; simp only
    have e : ((c.1 + c'.1) / 2 + μ * (σ * (c'.2 - c.2)) - c.1) * (σ * (c'.2 - c.2)) +
        ((c.2 + c'.2) / 2 + μ * -(σ * (c'.1 - c.1)) - c.2) * -(σ * (c'.1 - c.1)) = μ * σ ^ 2 * l2 := by
      simp only [l2, dx, dy]; ring
    rw [e, hσ]; positivity
  · apply far_of_exit _ _ _ _ hLc'.ge _ hn
    unfold tipL tipN; simp only
    have e : ((c.1 + c'.1) / 2 + μ * (σ * (c'.2 - c.2)) - c'.1) * (σ * (c'.2 - c.2)) +
        ((c.2 + c'.2) / 2 + μ * -(σ * (c'.1 - c.1)) - c'.2) * -(σ * (c'.1 - c.1)) = μ * σ ^ 2 * l2 := by
      simp only [l2, dx, dy]; ring
    rw [e, hσ]; positivity

/-- **Tip witness.**  An interior lens tip of the disks of `G i`, `G j` that no disk other than
`G i`, `G j`, `G k` reaches is covered by the disk of `G k`. -/
theorem tip_witness {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (i j k : Fin 12) (L n : Pt)
    (hL : 0 < L.1 ∧ L.1 < 1 ∧ 0 < L.2 ∧ L.2 < 1)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv L n ε) (G i))
    (hj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv L n ε) (G j))
    (hsep : ∀ m, m ≠ i → m ≠ j → m ≠ k → r ^ 2 < sqd L (G m)) : sqd L (G k) ≤ r ^ 2 := by
  apply forced hc L n k
  · apply evQ
    · have h := (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous fun ε : ℝ => L.1 + ε * n.1).continuousAt (x := 0)
      have ha : (0 : ℝ) < L.1 + 0 * n.1 := by rw [zero_mul, add_zero]; exact hL.1
      have hb : L.1 + 0 * n.1 < 1 := by rw [zero_mul, add_zero]; exact hL.2.1
      have a : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < L.1 + ε * n.1 := continuousAt_const.eventually_lt h ha
      have b : ∀ᶠ ε in 𝓝 (0 : ℝ), L.1 + ε * n.1 < 1 := h.eventually_lt continuousAt_const hb
      exact ((a.and b).filter_mono nhdsWithin_le_nhds).mono fun ε hε => ⟨hε.1.le, hε.2.le⟩
    · have h := (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous fun ε : ℝ => L.2 + ε * n.2).continuousAt (x := 0)
      have ha : (0 : ℝ) < L.2 + 0 * n.2 := by rw [zero_mul, add_zero]; exact hL.2.2.1
      have hb : L.2 + 0 * n.2 < 1 := by rw [zero_mul, add_zero]; exact hL.2.2.2
      have a : ∀ᶠ ε in 𝓝 (0 : ℝ), (0 : ℝ) < L.2 + ε * n.2 := continuousAt_const.eventually_lt h ha
      have b : ∀ᶠ ε in 𝓝 (0 : ℝ), L.2 + ε * n.2 < 1 := h.eventually_lt continuousAt_const hb
      exact ((a.and b).filter_mono nhdsWithin_le_nhds).mono fun ε hε => ⟨hε.1.le, hε.2.le⟩
  · intro m hm
    by_cases hmi : m = i
    · subst hmi; exact hi
    · by_cases hmj : m = j
      · subst hmj; exact hj
      · exact far_of_lt _ _ _ _ (hsep m hmi hmj hm)

/-- **Lens is nonempty.**  If the midpoint of `G i`, `G j` lies in `Q` and only these two disks can
reach it, then their distance is at most `2 r`. -/
theorem mid_reach {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (i j : Fin 12)
    (hM : (((G i).1 + (G j).1) / 2, ((G i).2 + (G j).2) / 2) ∈ Q)
    (hsep : ∀ m, m ≠ i → m ≠ j → r ^ 2 < sqd (((G i).1 + (G j).1) / 2, ((G i).2 + (G j).2) / 2) (G m)) :
    ((G j).1 - (G i).1) ^ 2 + ((G j).2 - (G i).2) ^ 2 ≤ 4 * r ^ 2 := by
  obtain ⟨m, hm⟩ := hc.2 _ hM
  by_cases h1 : m = i
  · subst h1; unfold sqd at hm; simp only at hm; nlinarith
  · by_cases h2 : m = j
    · subst h2; unfold sqd at hm; simp only at hm; nlinarith
    · exact absurd hm (not_le.mpr (hsep m h1 h2))

end P12
