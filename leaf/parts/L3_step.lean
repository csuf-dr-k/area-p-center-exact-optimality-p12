/-!
# Far-field leaf checker (step S0012): witness steps

A *fact* is a point of a rational box `X × Y` that lies in the closed disks (radius `r`) of the centers `cs`, and
in the disk of one center of `alts` when `alts ≠ []`.  A *step* derives one new fact from the box `B` of the
centers (the 24 coordinates of `envG G`) and from the facts already derived:

* `fix p f`: the rational point `p ∈ Q` is out of reach (`> THq`) of every center but `f` (`owner_of_sep`);
* `seg i j ts`: no other center reaches the segment from `G i` to `G j` (checked on the pieces `ts`), so the
  two disks meet (`seg_meet`) and contain the midpoint;
* `side d`: the chord end of the disk of `G k` on a side of `Q`, reduced by a symmetry `Tr` to the right end on the
  bottom side, is covered by `G cm` (`chord_end_h`, `side_witness_h`), with the radius split into pieces;
* `tip d`: the lens tip of two meeting disks lies in a region, inside `Q`, out of reach of every center outside
  `{i, j} ∪ alts` (bisection trees `chkT` over `G i`, `G j`, the tip parameter `μ` and `G m`), so it is covered
  by a disk of `alts` (`lens_tip`, `tip_witness_alts`).

Constants: `THq = 0.0409155354 > R12²` and `RLq = 26717/800000 ≤ r²`
(`pigeon_r`).  Own code (2026-12-12).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L3_step.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

open Filter Topology

/-- Upper threshold `THq > r²` and lower bound `RLq ≤ r²` of the leaf checker. -/
def THq : ℚ := 409155354 / 10000000000
def RLq : ℚ := 26717 / 800000

/-! ## Facts -/

/-- A point of `X × Y` in the disks of `cs`, and in the disk of one of `alts` (if `alts ≠ []`). -/
structure Fact where
  X : ℚ × ℚ
  Y : ℚ × ℚ
  cs : List (Fin 12)
  alts : List (Fin 12)
  deriving Inhabited

/-- Meaning of a fact. -/
def Fact.holds (r : ℝ) (G : Fin 12 → Pt) (f : Fact) : Prop :=
  ∃ P : Pt, InI f.X P.1 ∧ InI f.Y P.2 ∧ (∀ k ∈ f.cs, sqd P (G k) ≤ r ^ 2) ∧
    (f.alts = [] ∨ ∃ a ∈ f.alts, sqd P (G a) ≤ r ^ 2)

/-- A fact with a single alternative becomes a plain contact. -/
def mkFact (X Y : ℚ × ℚ) (cs alts : List (Fin 12)) : Fact :=
  match alts with
  | [a] => ⟨X, Y, cs ++ [a], []⟩
  | _ => ⟨X, Y, cs, alts⟩

lemma mkFact_holds (r : ℝ) (G : Fin 12 → Pt) (X Y : ℚ × ℚ) (cs alts : List (Fin 12)) (P : Pt)
    (hX : InI X P.1) (hY : InI Y P.2) (hcs : ∀ k ∈ cs, sqd P (G k) ≤ r ^ 2)
    (ha : ∃ a ∈ alts, sqd P (G a) ≤ r ^ 2) : (mkFact X Y cs alts).holds r G := by
  match alts, ha with
  | [a], ha =>
    obtain ⟨b, hb, h⟩ := ha
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨P, hX, hY, ?_, Or.inl rfl⟩
    intro k hk
    simp only [mkFact, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact hcs k hk
    · exact h
  | [], ha => exact absurd ha (by simp)
  | a :: b :: rest, ha => exact ⟨P, hX, hY, hcs, Or.inr ha⟩

/-! ## Boxes of the centers -/

/-- Interval of `(G k).1`, `(G k).2` in the box `B` of `envG G`. -/
def gX (B : List (ℚ × ℚ)) (k : Fin 12) : ℚ × ℚ := B.getD (2 * k.val) (0, 0)
def gY (B : List (ℚ × ℚ)) (k : Fin 12) : ℚ × ℚ := B.getD (2 * k.val + 1) (0, 0)

lemma gX_sound {B : List (ℚ × ℚ)} {G : Fin 12 → Pt} (hB : InB B (envG G)) (k : Fin 12) : InI (gX B k) (G k).1 := by
  have h := hB (2 * k.val)
  rw [envG_fst] at h
  exact h

lemma gY_sound {B : List (ℚ × ℚ)} {G : Fin 12 → Pt} (hB : InB B (envG G)) (k : Fin 12) : InI (gY B k) (G k).2 := by
  have h := hB (2 * k.val + 1)
  rw [envG_snd] at h
  exact h

/-- A check for every label. -/
def allFin (p : Fin 12 → Bool) : Bool := (List.finRange 12).all p

lemma allFin_sound {p : Fin 12 → Bool} (h : allFin p = true) (m : Fin 12) : p m = true := by
  unfold allFin at h
  rw [List.all_eq_true] at h
  exact h m (List.mem_finRange m)

lemma sqd_comm (p q : Pt) : sqd p q = sqd q p := by unfold sqd; ring

lemma lt_of_THq {r v : ℝ} (hr : r ^ 2 < (THq : ℝ)) (h : (THq : ℝ) < v) : r ^ 2 < v := lt_trans hr h

/-! ## Fixed points -/

def fixOK (B : List (ℚ × ℚ)) (px py : ℚ) (f : Fin 12) : Bool :=
  decide (0 ≤ px) && decide (px ≤ 1) && decide (0 ≤ py) && decide (py ≤ 1) &&
    allFin (fun m => decide (m = f) || bsep (px, px) (py, py) (gX B m) (gY B m) THq)

theorem fix_sound (B : List (ℚ × ℚ)) (px py : ℚ) (f : Fin 12) (h : fixOK B px py f = true) {r : ℝ}
    {G : Fin 12 → Pt} (hc : Cover Q G r) (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ)) :
    sqd ((px : ℝ), (py : ℝ)) (G f) ≤ r ^ 2 := by
  simp only [fixOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  apply owner_of_sep hc
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> exact_mod_cast (by assumption)
  · intro m hm
    have e := allFin_sound h5 m
    simp only [Bool.or_eq_true, decide_eq_true_eq, hm, false_or] at e
    exact lt_of_THq hr (bsep_sound _ _ _ _ _ e _ _ ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩
      (gX_sound hB m) (gY_sound hB m))

/-! ## Segment meets -/

def segLo (a b t0 t1 : ℚ) : ℚ := min ((1 - t0) * a + t0 * b) ((1 - t1) * a + t1 * b)
def segHi (a b t0 t1 : ℚ) : ℚ := max ((1 - t0) * a + t0 * b) ((1 - t1) * a + t1 * b)

/-- Enclosure of the coordinate `x + τ (y - x)`, `τ ∈ [t0, t1] ∩ [0, 1]`. -/
def segBox (I J : ℚ × ℚ) (t0 t1 : ℚ) : ℚ × ℚ := (segLo I.1 J.1 t0 t1, segHi I.2 J.2 t0 t1)

lemma segBox_sound (I J : ℚ × ℚ) (t0 t1 : ℚ) (x y τ : ℝ) (hx : InI I x) (hy : InI J y) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) (ht0 : (t0 : ℝ) ≤ τ) (ht1 : τ ≤ (t1 : ℝ)) : InI (segBox I J t0 t1) (x + τ * (y - x)) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have k1 : 0 ≤ (1 - τ) * (x - I.1) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ τ * (y - J.1) := mul_nonneg h0 (by linarith)
  have k3 : 0 ≤ (1 - τ) * (I.2 - x) := mul_nonneg (by linarith) (by linarith)
  have k4 : 0 ≤ τ * (J.2 - y) := mul_nonneg h0 (by linarith)
  constructor
  · simp only [segBox, segLo]
    push_cast
    rcases le_total (I.1 : ℝ) (J.1 : ℝ) with h | h
    · have := min_le_left ((1 - (t0 : ℝ)) * I.1 + t0 * J.1) ((1 - (t1 : ℝ)) * I.1 + t1 * J.1)
      nlinarith
    · have := min_le_right ((1 - (t0 : ℝ)) * I.1 + t0 * J.1) ((1 - (t1 : ℝ)) * I.1 + t1 * J.1)
      nlinarith
  · simp only [segBox, segHi]
    push_cast
    rcases le_total (I.2 : ℝ) (J.2 : ℝ) with h | h
    · have := le_max_right ((1 - (t0 : ℝ)) * I.2 + t0 * J.2) ((1 - (t1 : ℝ)) * I.2 + t1 * J.2)
      nlinarith
    · have := le_max_left ((1 - (t0 : ℝ)) * I.2 + t0 * J.2) ((1 - (t1 : ℝ)) * I.2 + t1 * J.2)
      nlinarith

def segPiece (B : List (ℚ × ℚ)) (i j : Fin 12) (t0 t1 : ℚ) : Bool :=
  allFin (fun m => decide (m = i) || decide (m = j) ||
    bsep (segBox (gX B i) (gX B j) t0 t1) (segBox (gY B i) (gY B j) t0 t1) (gX B m) (gY B m) THq)

/-- The pieces `[t0, t1], [t1, t2], …` must reach `1`. -/
def segOK (B : List (ℚ × ℚ)) (i j : Fin 12) : ℚ → List ℚ → Bool
  | t0, [] => decide (1 ≤ t0)
  | t0, t1 :: ts => segPiece B i j t0 t1 && segOK B i j t1 ts

/-- Pieces from `0`: the first piece `[0, t1]` is checked explicitly. -/
def segOK0 (B : List (ℚ × ℚ)) (i j : Fin 12) : List ℚ → Bool
  | [] => false
  | t1 :: ts => segPiece B i j 0 t1 && segOK B i j t1 ts

lemma segPiece_sound (B : List (ℚ × ℚ)) (i j : Fin 12) {G : Fin 12 → Pt} (hB : InB B (envG G)) (t0 t1 : ℚ)
    (h : segPiece B i j t0 t1 = true) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (ht0 : (t0 : ℝ) ≤ τ) (ht1 : τ ≤ (t1 : ℝ))
    (m : Fin 12) (hmi : m ≠ i) (hmj : m ≠ j) : (THq : ℝ) < sqd (segP (G i) (G j) τ) (G m) := by
  have e := allFin_sound h m
  simp only [Bool.or_eq_true, decide_eq_true_eq, hmi, hmj, false_or] at e
  exact bsep_sound _ _ _ _ _ e _ _ (segBox_sound _ _ _ _ _ _ _ (gX_sound hB i) (gX_sound hB j) h0 h1 ht0 ht1)
    (segBox_sound _ _ _ _ _ _ _ (gY_sound hB i) (gY_sound hB j) h0 h1 ht0 ht1) (gX_sound hB m) (gY_sound hB m)

lemma segOK_sound (B : List (ℚ × ℚ)) (i j : Fin 12) {G : Fin 12 → Pt} (hB : InB B (envG G)) :
    ∀ (ts : List ℚ) (t0 : ℚ), segOK B i j t0 ts = true → ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (t0 : ℝ) < τ →
      ∀ m, m ≠ i → m ≠ j → (THq : ℝ) < sqd (segP (G i) (G j) τ) (G m)
  | [], t0, h, τ, _, h1, ht, _, _, _ => by
    simp only [segOK, decide_eq_true_eq] at h
    have : (1 : ℝ) ≤ t0 := by exact_mod_cast h
    exact absurd (lt_of_le_of_lt this ht) (not_lt.mpr h1)
  | t1 :: ts, t0, h, τ, h0, h1, ht, m, hmi, hmj => by
    simp only [segOK, Bool.and_eq_true] at h
    rcases le_or_gt τ (t1 : ℝ) with h2 | h2
    · exact segPiece_sound B i j hB t0 t1 h.1 τ h0 h1 ht.le h2 m hmi hmj
    · exact segOK_sound B i j hB ts t1 h.2 τ h0 h1 h2 m hmi hmj

lemma segOK0_sound (B : List (ℚ × ℚ)) (i j : Fin 12) {G : Fin 12 → Pt} (hB : InB B (envG G)) (ts : List ℚ)
    (h : segOK0 B i j ts = true) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (m : Fin 12) (hmi : m ≠ i) (hmj : m ≠ j) :
    (THq : ℝ) < sqd (segP (G i) (G j) τ) (G m) := by
  match ts, h with
  | [], h => simp [segOK0] at h
  | t1 :: ts, h =>
    simp only [segOK0, Bool.and_eq_true] at h
    rcases le_or_gt τ (t1 : ℝ) with h2 | h2
    · exact segPiece_sound B i j hB 0 t1 h.1 τ h0 h1 (by simpa using h0) h2 m hmi hmj
    · exact segOK_sound B i j hB ts t1 h.2 τ h0 h1 h2 m hmi hmj

/-- The midpoint fact of a segment meet. -/
def segFact (B : List (ℚ × ℚ)) (i j : Fin 12) : Fact :=
  ⟨(((gX B i).1 + (gX B j).1) / 2, ((gX B i).2 + (gX B j).2) / 2),
   (((gY B i).1 + (gY B j).1) / 2, ((gY B i).2 + (gY B j).2) / 2), [i, j], []⟩

lemma mid_in (I J : ℚ × ℚ) (x y : ℝ) (hx : InI I x) (hy : InI J y) :
    InI ((I.1 + J.1) / 2, (I.2 + J.2) / 2) ((x + y) / 2) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor <;> simp only <;> push_cast <;> linarith

theorem seg_fact_sound (B : List (ℚ × ℚ)) (i j : Fin 12) (ts : List ℚ) (h : segOK0 B i j ts = true) {r : ℝ}
    {G : Fin 12 → Pt} (hG : LCover r G) (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ)) :
    (segFact B i j).holds r G := by
  have hm := seg_meet hG.cover hG.memQ i j (fun m hmi hmj τ h0 h1 =>
    lt_of_THq hr (segOK0_sound B i j hB ts h τ h0 h1 m hmi hmj))
  refine ⟨(((G i).1 + (G j).1) / 2, ((G i).2 + (G j).2) / 2), mid_in _ _ _ _ (gX_sound hB i) (gX_sound hB j),
    mid_in _ _ _ _ (gY_sound hB i) (gY_sound hB j), ?_, Or.inl rfl⟩
  intro k hk
  simp only [segFact, List.mem_cons, List.not_mem_nil, or_false] at hk
  unfold sqd at hm ⊢
  rcases hk with rfl | rfl <;> simp only <;> nlinarith

end P12
