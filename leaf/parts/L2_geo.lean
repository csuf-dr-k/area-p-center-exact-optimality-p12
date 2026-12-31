/-!
# Far-field leaf checker (step S0012): geometric lemmas

* rational intervals `InI`, box separation `bsep` with soundness;
* the eight symmetries `Tr` of the square (a swap of the coordinates, then reflections), their action on
  points and on rational boxes, and the transfer of a covering;
* `tip_witness_alts`: a lens tip that no disk outside `{i, j} ∪ A` reaches is covered by a disk of `A`
  (generalizes `tip_witness` of `parts/N_gen.lean`);
* `seg_meet`: if no other disk reaches the segment between two centers, the two disks meet;
* coordinates of `envG`.

Own code (2026-12-12), using `forced`-style limit arguments from `parts/N_gen.lean`.
No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L2_geo.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

open Filter Topology

/-! ## Rational intervals and box separation -/

/-- `x` lies in the rational interval `I`. -/
def InI (I : ℚ × ℚ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

/-- Gap between two intervals (`0` if they meet). -/
def gap (I J : ℚ × ℚ) : ℚ := max 0 (max (J.1 - I.2) (I.1 - J.2))

lemma gap_le (I J : ℚ × ℚ) (x z : ℝ) (hx : InI I x) (hz : InI J z) : ((gap I J : ℚ) : ℝ) ^ 2 ≤ (x - z) ^ 2 := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hz
  unfold gap
  push_cast
  have hg : 0 ≤ max (0 : ℝ) (max ((J.1 : ℝ) - I.2) ((I.1 : ℝ) - J.2)) := le_max_left _ _
  rcases le_total (max ((J.1 : ℝ) - I.2) ((I.1 : ℝ) - J.2)) 0 with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (x - z)]
  · rw [max_eq_right h]
    rcases le_total ((J.1 : ℝ) - I.2) ((I.1 : ℝ) - J.2) with h' | h'
    · rw [max_eq_right h'] at h ⊢; nlinarith
    · rw [max_eq_left h'] at h ⊢; nlinarith

/-- Box separation: every point of the box `X × Y` is at squared distance `> T` from every point of `MX × MY`. -/
def bsep (X Y MX MY : ℚ × ℚ) (T : ℚ) : Bool := decide (T < gap X MX ^ 2 + gap Y MY ^ 2)

lemma bsep_sound (X Y MX MY : ℚ × ℚ) (T : ℚ) (h : bsep X Y MX MY T = true) (p m : Pt) (hpx : InI X p.1)
    (hpy : InI Y p.2) (hmx : InI MX m.1) (hmy : InI MY m.2) : (T : ℝ) < sqd p m := by
  unfold bsep at h
  have h' : ((T : ℚ) : ℝ) < ((gap X MX ^ 2 + gap Y MY ^ 2 : ℚ) : ℝ) := by exact_mod_cast of_decide_eq_true h
  push_cast at h'
  have e1 := gap_le X MX p.1 m.1 hpx hmx
  have e2 := gap_le Y MY p.2 m.2 hpy hmy
  unfold sqd
  linarith

/-! ## Symmetries of the square -/

/-- A symmetry of the square: swap the coordinates if `sw`, then reflect `x ↦ 1 - x` if `fx`, `y ↦ 1 - y` if `fy`. -/
structure Tr where
  sw : Bool
  fx : Bool
  fy : Bool
  deriving Inhabited

/-- `t ↦ 1 - t` if `b`. -/
def flipR (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

/-- The symmetry acting on points. -/
def Tr.ap (T : Tr) (p : Pt) : Pt :=
  (flipR T.fx (if T.sw then p.2 else p.1), flipR T.fy (if T.sw then p.1 else p.2))

/-- Its inverse. -/
def Tr.inv (T : Tr) (q : Pt) : Pt :=
  if T.sw then (flipR T.fy q.2, flipR T.fx q.1) else (flipR T.fx q.1, flipR T.fy q.2)

lemma flipR_flipR (b : Bool) (t : ℝ) : flipR b (flipR b t) = t := by cases b <;> simp [flipR]

lemma Tr.ap_inv (T : Tr) (q : Pt) : T.ap (T.inv q) = q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw <;> simp [Tr.ap, Tr.inv, flipR_flipR]

lemma Tr.inv_ap (T : Tr) (p : Pt) : T.inv (T.ap p) = p := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw <;> simp [Tr.ap, Tr.inv, flipR_flipR]

lemma flipR_sq (b : Bool) (s t : ℝ) : (flipR b s - flipR b t) ^ 2 = (s - t) ^ 2 := by
  cases b
  · simp [flipR]
  · simp only [flipR, ite_true]; ring

lemma Tr.sqd_ap (T : Tr) (p q : Pt) : sqd (T.ap p) (T.ap q) = sqd p q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · simp only [Tr.ap, sqd, Bool.false_eq_true, ite_false, flipR_sq]
  · simp only [Tr.ap, sqd, ite_true, flipR_sq]; ring

lemma flipR_unit (b : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ flipR b t ∧ flipR b t ≤ 1 := by
  cases b <;> simp [flipR] <;> constructor <;> linarith

lemma Tr.ap_mem (T : Tr) (p : Pt) (hp : p ∈ Q) : T.ap p ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fx _ h3 h4).1, (flipR_unit fx _ h3 h4).2, (flipR_unit fy _ h1 h2).1, (flipR_unit fy _ h1 h2).2⟩

lemma Tr.inv_mem (T : Tr) (q : Pt) (hq : q ∈ Q) : T.inv q ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2, (flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2⟩

/-- A covering is carried to a covering. -/
lemma Tr.cover (T : Tr) {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) : Cover Q (fun i => T.ap (G i)) r := by
  refine ⟨hc.1, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hc.2 (T.inv x) (T.inv_mem x hx)
  refine ⟨i, ?_⟩
  have e := T.sqd_ap (T.inv x) (G i)
  rw [T.ap_inv] at e
  rw [e]; exact hi

/-- Reflection of a rational interval. -/
def flipI (b : Bool) (I : ℚ × ℚ) : ℚ × ℚ := if b then (1 - I.2, 1 - I.1) else I

lemma flipI_sound (b : Bool) (I : ℚ × ℚ) (t : ℝ) (h : InI I t) : InI (flipI b I) (flipR b t) := by
  obtain ⟨h1, h2⟩ := h
  cases b
  · exact ⟨h1, h2⟩
  · simp only [flipI, flipR, InI, ite_true]; push_cast; constructor <;> linarith

/-- The intervals of `T.ap p` from the intervals `I`, `J` of `p`. -/
def Tr.box (T : Tr) (I J : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  (flipI T.fx (if T.sw then J else I), flipI T.fy (if T.sw then I else J))

/-- The intervals of `T.inv q` from the intervals `I`, `J` of `q`. -/
def Tr.ibox (T : Tr) (I J : ℚ × ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  if T.sw then (flipI T.fy J, flipI T.fx I) else (flipI T.fx I, flipI T.fy J)

lemma Tr.box_sound (T : Tr) (I J : ℚ × ℚ) (p : Pt) (h1 : InI I p.1) (h2 : InI J p.2) :
    InI (T.box I J).1 (T.ap p).1 ∧ InI (T.box I J).2 (T.ap p).2 := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨flipI_sound fx I _ h1, flipI_sound fy J _ h2⟩
  · exact ⟨flipI_sound fx J _ h2, flipI_sound fy I _ h1⟩

lemma Tr.ibox_sound (T : Tr) (I J : ℚ × ℚ) (q : Pt) (h1 : InI I q.1) (h2 : InI J q.2) :
    InI (T.ibox I J).1 (T.inv q).1 ∧ InI (T.ibox I J).2 (T.inv q).2 := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨flipI_sound fx I _ h1, flipI_sound fy J _ h2⟩
  · exact ⟨flipI_sound fy J _ h2, flipI_sound fx I _ h1⟩

/-! ## Lens tips with several possible third disks -/

/-- **Tip witness with alternatives.**  An interior lens tip of the disks of `G i`, `G j` that no disk outside
`{i, j}` and the list `A` reaches is covered by a disk of `A`. -/
theorem tip_witness_alts {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (i j : Fin 12) (A : List (Fin 12)) (L n : Pt)
    (hL : 0 < L.1 ∧ L.1 < 1 ∧ 0 < L.2 ∧ L.2 < 1)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv L n ε) (G i))
    (hj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv L n ε) (G j))
    (hsep : ∀ m, m ≠ i → m ≠ j → m ∉ A → r ^ 2 < sqd L (G m)) : ∃ a ∈ A, sqd L (G a) ≤ r ^ 2 := by
  by_contra hne
  push Not at hne
  have hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), mv L n ε ∈ Q := by
    apply evQ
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
  have hall : ∀ m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), r ^ 2 < sqd (mv L n ε) (G m) := by
    intro m
    by_cases hmi : m = i
    · subst hmi; exact hi
    · by_cases hmj : m = j
      · subst hmj; exact hj
      · by_cases hmA : m ∈ A
        · exact far_of_lt _ _ _ _ (hne m hmA)
        · exact far_of_lt _ _ _ _ (hsep m hmi hmj hmA)
  obtain ⟨ε, hεQ, hεf⟩ := (hQ.and (Filter.eventually_all.2 hall)).exists
  obtain ⟨m, hm⟩ := hc.2 _ hεQ
  exact absurd hm (not_le.mpr (hεf m))

/-! ## Two disks that share a segment meet -/

/-- Point of the segment from `a` to `b`. -/
def segP (a b : Pt) (τ : ℝ) : Pt := (a.1 + τ * (b.1 - a.1), a.2 + τ * (b.2 - a.2))

lemma segP_mem (a b : Pt) (ha : a ∈ Q) (hb : b ∈ Q) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : segP a b τ ∈ Q := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [segP] <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma continuous_sqd_segP (a b c : Pt) : Continuous fun τ : ℝ => sqd (segP a b τ) c := by
  unfold sqd segP; fun_prop

/-- **Segment meet.**  If every point of the segment between `G i` and `G j` is at distance `> r` from every other
center, the disks of `G i` and `G j` meet: `|G i - G j|² ≤ 4 r²`. -/
theorem seg_meet {G : Fin 12 → Pt} {r : ℝ} (hc : Cover Q G r) (hQ : ∀ k, G k ∈ Q) (i j : Fin 12)
    (hsep : ∀ m, m ≠ i → m ≠ j → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → r ^ 2 < sqd (segP (G i) (G j) τ) (G m)) :
    sqd (G i) (G j) ≤ 4 * r ^ 2 := by
  set A := {τ : ℝ | sqd (segP (G i) (G j) τ) (G i) ≤ r ^ 2} with hA
  set B := {τ : ℝ | sqd (segP (G i) (G j) τ) (G j) ≤ r ^ 2} with hB
  have cA : IsClosed A := isClosed_le (continuous_sqd_segP _ _ _) continuous_const
  have cB : IsClosed B := isClosed_le (continuous_sqd_segP _ _ _) continuous_const
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro τ hτ
    obtain ⟨m, hm⟩ := hc.2 _ (segP_mem _ _ (hQ i) (hQ j) τ hτ.1 hτ.2)
    by_cases hmi : m = i
    · subst hmi; exact Or.inl hm
    · by_cases hmj : m = j
      · subst hmj; exact Or.inr hm
      · exact absurd hm (not_le.mpr (hsep m hmi hmj τ hτ.1 hτ.2))
  have h0 : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty := by
    refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
    show sqd (segP (G i) (G j) 0) (G i) ≤ r ^ 2
    have : sqd (segP (G i) (G j) 0) (G i) = 0 := by unfold sqd segP; ring
    rw [this]; exact sq_nonneg r
  have h1 : (Set.Icc (0 : ℝ) 1 ∩ B).Nonempty := by
    refine ⟨1, ⟨zero_le_one, le_refl _⟩, ?_⟩
    show sqd (segP (G i) (G j) 1) (G j) ≤ r ^ 2
    have : sqd (segP (G i) (G j) 1) (G j) = 0 := by unfold sqd segP; ring
    rw [this]; exact sq_nonneg r
  obtain ⟨τ, -, hτA, hτB⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc A B cA cB hsub h0 h1
  have := same_disk (G i) (G j) (segP (G i) (G j) τ) (r ^ 2)
    (by rw [show sqd (G i) (segP (G i) (G j) τ) = sqd (segP (G i) (G j) τ) (G i) by unfold sqd; ring]; exact hτA)
    (by rw [show sqd (G j) (segP (G i) (G j) τ) = sqd (segP (G i) (G j) τ) (G j) by unfold sqd; ring]; exact hτB)
  exact this

/-! ## Coordinates of `envG` -/

lemma envG_fst (G : Fin 12 → Pt) (k : Fin 12) : envG G (2 * k.val) = (G k).1 := by
  fin_cases k <;> rfl

lemma envG_snd (G : Fin 12 → Pt) (k : Fin 12) : envG G (2 * k.val + 1) = (G k).2 := by
  fin_cases k <;> rfl

lemma envG_ge (G : Fin 12 → Pt) (v : ℕ) (hv : 24 ≤ v) : envG G v = 0 := by
  unfold envG
  rw [List.getD_eq_default]
  simp only [List.length_cons, List.length_nil]
  omega

end P12
