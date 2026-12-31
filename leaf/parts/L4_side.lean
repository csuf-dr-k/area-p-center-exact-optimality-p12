/-!
# Far-field leaf checker (step S0012): side witnesses

The side step starts from a fact whose point `P` lies on a side of `Q` in the disk of `G k`.  A symmetry `Tr` of
the square carries that side to the bottom side `y = 0` and the direction of the chain to `+x`.  In the image,
the chord of the disk of `G' k = Tr (G k)` on the bottom side ends at `E ≥ (Tr P).1` (`chord_end_h`); the radius
range `[RLq, THq)` of `r²` is cut into pieces `[ρa, ρb]`, on which `E` lies in `[a0, a1]` with
`a0 = max klo (x_lo + wmin)`, `a1 = x_hi + wmax` (`wmin ≤ √(ρa - y_hi²)`, `wmax ≥ √(ρb - y_lo²)`, rational).
If `E < 1` and every other center but `G' cm` is out of reach (`> ρb`) of `[a0, a1] × {0}`, the point `(E, 0)` is
covered by `G' cm` (`side_witness_h`).  The new fact is `Tr⁻¹ (E, 0)` with contacts `k`, `cm`.

Own code (2026-12-12).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L4_side.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

/-- Side-step data: symmetry, chain disk `k`, next disk `cm`, start fact `qf`, output range `[x0, x1]`, radius
pieces `(ρb, wmin, wmax)`. -/
structure SideD where
  tr : Tr
  k : Fin 12
  cm : Fin 12
  qf : ℕ
  x0 : ℚ
  x1 : ℚ
  ps : List (ℚ × ℚ × ℚ)
  deriving Inhabited

/-- Box of the image of center `m` under the symmetry. -/
def tbx (B : List (ℚ × ℚ)) (T : Tr) (m : Fin 12) : (ℚ × ℚ) × (ℚ × ℚ) := T.box (gX B m) (gY B m)

/-- Lower end of the chord-end range on a piece. -/
def sA0 (B : List (ℚ × ℚ)) (d : SideD) (klo wmin : ℚ) : ℚ := max klo ((tbx B d.tr d.k).1.1 + wmin)

/-- Upper end of the chord-end range on a piece. -/
def sA1 (B : List (ℚ × ℚ)) (d : SideD) (wmax : ℚ) : ℚ := (tbx B d.tr d.k).1.2 + wmax

/-- One radius piece `ρa ≤ r² ≤ ρb`. -/
def sidePiece (B : List (ℚ × ℚ)) (d : SideD) (klo ρa ρb wmin wmax : ℚ) : Bool :=
  decide (wmin ≤ 0 ∨ wmin ^ 2 ≤ ρa - (tbx B d.tr d.k).2.2 ^ 2) && decide (0 ≤ wmax) &&
    decide (ρb - (max 0 (tbx B d.tr d.k).2.1) ^ 2 ≤ wmax ^ 2) &&
    (decide (sA1 B d wmax < sA0 B d klo wmin) ||
      (decide (0 ≤ sA0 B d klo wmin) && decide (sA1 B d wmax < 1) && decide (d.x0 ≤ sA0 B d klo wmin) &&
        decide (sA1 B d wmax ≤ d.x1) &&
        allFin (fun m => decide (m = d.k) || decide (m = d.cm) ||
          bsep (sA0 B d klo wmin, sA1 B d wmax) (0, 0) (tbx B d.tr m).1 (tbx B d.tr m).2 ρb)))

/-- The pieces from `ρa` on; the last upper end must reach `THq`. -/
def sideRec (B : List (ℚ × ℚ)) (d : SideD) (klo : ℚ) : ℚ → List (ℚ × ℚ × ℚ) → Bool
  | ρa, [] => decide (THq ≤ ρa)
  | ρa, (ρb, wmin, wmax) :: ps => sidePiece B d klo ρa ρb wmin wmax && sideRec B d klo ρb ps

/-- Start box of the chain in the image frame. -/
def sStart (F : List Fact) (d : SideD) : (ℚ × ℚ) × (ℚ × ℚ) :=
  d.tr.box (F.getD d.qf default).X (F.getD d.qf default).Y

def sideOK (B : List (ℚ × ℚ)) (F : List Fact) (d : SideD) : Bool :=
  decide (d.qf < F.length) && decide (d.k ∈ (F.getD d.qf default).cs) && decide ((sStart F d).2 = (0, 0)) &&
    sideRec B d (sStart F d).1.1 RLq d.ps

/-- The new fact `Tr⁻¹ (E, 0)` with contacts `k`, `cm`. -/
def sideFact (d : SideD) : Fact :=
  ⟨(d.tr.ibox (d.x0, d.x1) (0, 0)).1, (d.tr.ibox (d.x0, d.x1) (0, 0)).2, [d.k, d.cm], []⟩

/-! ## Soundness -/

section
variable (B : List (ℚ × ℚ)) (d : SideD) (g : Fin 12 → Pt)
  (hg : ∀ m, InI (tbx B d.tr m).1 (g m).1 ∧ InI (tbx B d.tr m).2 (g m).2) (hgk0 : 0 ≤ (g d.k).2)

include hg hgk0 in
lemma sidePiece_sound (klo ρa ρb wmin wmax : ℚ) (h : sidePiece B d klo ρa ρb wmin wmax = true) (E t r2 : ℝ)
    (htE : t ≤ E) (hkt : (klo : ℝ) ≤ t) (hcE : (g d.k).1 ≤ E) (hE : (E - (g d.k).1) ^ 2 = r2 - (0 - (g d.k).2) ^ 2)
    (hra : (ρa : ℝ) ≤ r2) (hrb : r2 ≤ (ρb : ℝ)) :
    0 ≤ E ∧ E < 1 ∧ (d.x0 : ℝ) ≤ E ∧ E ≤ (d.x1 : ℝ) ∧ ∀ m, m ≠ d.k → m ≠ d.cm → r2 < sqd (E, 0) (g m) := by
  simp only [sidePiece, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw1, hw2⟩, hw3⟩, hrest⟩ := h
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hg d.k
  set cx := (g d.k).1
  set cy := (g d.k).2
  have hw2' : (0 : ℝ) ≤ wmax := by exact_mod_cast hw2
  -- `E ≥ cx + wmin`
  have hlo : cx + (wmin : ℝ) ≤ E := by
    rcases hw1 with h | h
    · have : (wmin : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have h' : (wmin : ℝ) ^ 2 ≤ ρa - ((tbx B d.tr d.k).2.2 : ℝ) ^ 2 := by exact_mod_cast h
      have hcy2 : cy ^ 2 ≤ ((tbx B d.tr d.k).2.2 : ℝ) ^ 2 := by nlinarith
      by_contra hc
      push Not at hc
      rcases le_total (wmin : ℝ) 0 with hw | hw
      · linarith
      · nlinarith
  -- `E ≤ cx + wmax`
  have hhi : E ≤ cx + (wmax : ℝ) := by
    have h' : (ρb : ℝ) - (max 0 ((tbx B d.tr d.k).2.1 : ℝ)) ^ 2 ≤ (wmax : ℝ) ^ 2 := by exact_mod_cast hw3
    have hm0 : (0 : ℝ) ≤ max 0 ((tbx B d.tr d.k).2.1 : ℝ) := le_max_left _ _
    have hm1 : max 0 ((tbx B d.tr d.k).2.1 : ℝ) ≤ cy := max_le hgk0 hy1
    have hcy2 : (max 0 ((tbx B d.tr d.k).2.1 : ℝ)) ^ 2 ≤ cy ^ 2 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  have ha0 : ((sA0 B d klo wmin : ℚ) : ℝ) ≤ E := by
    simp only [sA0]
    push_cast
    exact max_le (by linarith) (by linarith)
  have ha1 : E ≤ ((sA1 B d wmax : ℚ) : ℝ) := by
    simp only [sA1]
    push_cast
    linarith
  rcases hrest with hx | ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  · exfalso
    have : ((sA1 B d wmax : ℚ) : ℝ) < ((sA0 B d klo wmin : ℚ) : ℝ) := by exact_mod_cast hx
    linarith
  · have h0' : (0 : ℝ) ≤ ((sA0 B d klo wmin : ℚ) : ℝ) := by exact_mod_cast h0
    have h1' : ((sA1 B d wmax : ℚ) : ℝ) < 1 := by exact_mod_cast h1
    have h2' : (d.x0 : ℝ) ≤ ((sA0 B d klo wmin : ℚ) : ℝ) := by exact_mod_cast h2
    have h3' : ((sA1 B d wmax : ℚ) : ℝ) ≤ (d.x1 : ℝ) := by exact_mod_cast h3
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro m hm1 hm2
    have e := allFin_sound h4 m
    simp only [Bool.or_eq_true, decide_eq_true_eq, hm1, hm2, false_or] at e
    have hs := bsep_sound _ _ _ _ _ e (E, 0) (g m) ⟨ha0, ha1⟩ ⟨by simp, by simp⟩ (hg m).1 (hg m).2
    linarith

include hg hgk0 in
lemma sideRec_sound (klo : ℚ) (E t r2 : ℝ) (htE : t ≤ E) (hkt : (klo : ℝ) ≤ t) (hcE : (g d.k).1 ≤ E)
    (hE : (E - (g d.k).1) ^ 2 = r2 - (0 - (g d.k).2) ^ 2) (hr : r2 < (THq : ℝ)) :
    ∀ (ps : List (ℚ × ℚ × ℚ)) (ρa : ℚ), sideRec B d klo ρa ps = true → (ρa : ℝ) ≤ r2 →
      0 ≤ E ∧ E < 1 ∧ (d.x0 : ℝ) ≤ E ∧ E ≤ (d.x1 : ℝ) ∧ ∀ m, m ≠ d.k → m ≠ d.cm → r2 < sqd (E, 0) (g m)
  | [], ρa, h, hra => by
    simp only [sideRec, decide_eq_true_eq] at h
    have : (THq : ℝ) ≤ ρa := by exact_mod_cast h
    exact absurd (lt_of_le_of_lt (le_trans this hra) hr) (lt_irrefl _)
  | (ρb, wmin, wmax) :: ps, ρa, h, hra => by
    simp only [sideRec, Bool.and_eq_true] at h
    rcases le_total r2 (ρb : ℝ) with hb | hb
    · exact sidePiece_sound B d g hg hgk0 klo ρa ρb wmin wmax h.1 E t r2 htE hkt hcE hE hra hb
    · exact sideRec_sound klo E t r2 htE hkt hcE hE hr ps ρb h.2 hb

end

lemma getD_mem (F : List Fact) (q : ℕ) (h : q < F.length) : F.getD q default ∈ F := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- **Soundness of the side step.** -/
theorem side_fact_sound (B : List (ℚ × ℚ)) (F : List Fact) (d : SideD) (h : sideOK B F d = true) {r : ℝ}
    {G : Fin 12 → Pt} (hG : LCover r G) (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ))
    (hρ : (RLq : ℝ) ≤ r ^ 2) (hF : ∀ f ∈ F, f.holds r G) : (sideFact d).holds r G := by
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hk⟩, h0⟩, hrec⟩ := h
  obtain ⟨P, hPX, hPY, hPc, -⟩ := hF _ (getD_mem F d.qf hq)
  have hPk := hPc d.k hk
  set T := d.tr with hT
  set G' : Fin 12 → Pt := fun m => T.ap (G m) with hG'
  have hc' : Cover Q G' r := T.cover hG.cover
  have hS := T.box_sound _ _ P hPX hPY
  have hS2 : InI (sStart F d).2 (T.ap P).2 := hS.2
  rw [h0] at hS2
  have hP2 : (T.ap P).2 = 0 := le_antisymm (by simpa using hS2.2) (by simpa using hS2.1)
  have ht : sqd ((T.ap P).1, 0) (G' d.k) ≤ r ^ 2 := by
    have e : ((T.ap P).1, (0 : ℝ)) = T.ap P := Prod.ext rfl hP2.symm
    rw [e]
    show sqd (T.ap P) (T.ap (G d.k)) ≤ r ^ 2
    rw [T.sqd_ap]
    exact hPk
  obtain ⟨E, htE, hcE, hE, hEk, hexit⟩ := chord_end_h r 0 _ (G' d.k) ht
  have hg : ∀ m, InI (tbx B T m).1 (G' m).1 ∧ InI (tbx B T m).2 (G' m).2 := fun m =>
    T.box_sound _ _ (G m) (gX_sound hB m) (gY_sound hB m)
  have hgk0 : 0 ≤ (G' d.k).2 := (T.ap_mem (G d.k) (hG.memQ d.k)).2.2.1
  have hkt : (((sStart F d).1.1 : ℚ) : ℝ) ≤ (T.ap P).1 := hS.1.1
  obtain ⟨hE0, hE1, hx0, hx1, hsep⟩ :=
    sideRec_sound B d G' hg hgk0 _ E _ (r ^ 2) htE hkt hcE hE hr d.ps RLq hrec hρ
  have hcm : sqd (E, 0) (G' d.cm) ≤ r ^ 2 :=
    side_witness_h hc' 0 (Or.inl rfl) d.k d.cm E hE0 hE1 hexit (fun m h1 h2 => hsep m h1 h2)
  have hbox := T.ibox_sound (d.x0, d.x1) (0, 0) (E, 0) ⟨hx0, hx1⟩ ⟨by simp, by simp⟩
  refine ⟨T.inv (E, 0), hbox.1, hbox.2, ?_, Or.inl rfl⟩
  intro m hm
  simp only [sideFact, List.mem_cons, List.not_mem_nil, or_false] at hm
  have key : ∀ m, sqd (T.inv (E, 0)) (G m) = sqd (E, 0) (G' m) := fun m => by
    rw [← T.sqd_ap, T.ap_inv]
  rcases hm with rfl | rfl
  · rw [key]; exact le_of_eq hEk
  · rw [key]; exact hcm

end P12
