/-!
# Far-field leaf checker (step S0012): lens-tip witnesses

Variables of the tip expressions (environment `tenv`): `0..3` the coordinates of `G i`, `G j`, `4` the tip
parameter `μ` (`L = M + μ n`, `μ² ℓ² = r² - ℓ²/4`, `lens_tip`), `5, 6` the coordinates of a third center `G m`.
Every bisection-tree leaf certifies one of `INF = ℓ² (1/4 + μ²) - THq > 0` (impossible: that is `r² - THq`),
`LOW = RLq - ℓ² (1/4 + μ²) > 0` (impossible: `r² ≥ RLq`), or the goal: an inside-`Q` or region inequality of
the tip, or a separation `|L - G m|² - r² > 0`, written as `a·b + 2 σ μ (a × b)` (`a = G i - G m`,
`b = G j - G m`, three algebraic forms) or as `|L - G m|² - THq`.

Own code (2026-12-12), following the S0007 formulation of `generators/gen_nfw.py` and the engine's
`tip_tree` (`discovery/mwr_inc.h`).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L5_tip.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

/-- Environment of the tip expressions. -/
noncomputable def tenv (a b c d e f g : ℝ) : ℕ → ℝ := fun n => [a, b, c, d, e, f, g].getD n 0

lemma inB7 {I0 I1 I2 I3 I4 I5 I6 : ℚ × ℚ} {a b c d e f g : ℝ} (h0 : InI I0 a) (h1 : InI I1 b) (h2 : InI I2 c)
    (h3 : InI I3 d) (h4 : InI I4 e) (h5 : InI I5 f) (h6 : InI I6 g) :
    InB [I0, I1, I2, I3, I4, I5, I6] (tenv a b c d e f g) := by
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | n + 7 => simp [tenv]

lemma inB5 {I0 I1 I2 I3 I4 : ℚ × ℚ} {a b c d e : ℝ} (h0 : InI I0 a) (h1 : InI I1 b) (h2 : InI I2 c)
    (h3 : InI I3 d) (h4 : InI I4 e) : InB [I0, I1, I2, I3, I4] (tenv a b c d e 0 0) := by
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => simp [tenv]
  | 6 => simp [tenv]
  | n + 7 => simp [tenv]

lemma inB4 {I0 I1 I2 I3 : ℚ × ℚ} {a b c d : ℝ} (h0 : InI I0 a) (h1 : InI I1 b) (h2 : InI I2 c)
    (h3 : InI I3 d) : InB [I0, I1, I2, I3] (tenv a b c d 0 0 0) := by
  intro n
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => simp [tenv]
  | 5 => simp [tenv]
  | 6 => simp [tenv]
  | n + 7 => simp [tenv]

/-! ## Expressions -/

def eDxP : PE := .sub (.var 2) (.var 0)
def eDyP : PE := .sub (.var 3) (.var 1)
def eL2 : PE := .add (.sq eDxP) (.sq eDyP)
def eR2 : PE := .mul eL2 (.add (.cst (1 / 4)) (.sq (.var 4)))
def eINF : PE := .sub eR2 (.cst THq)
def eLOW : PE := .sub (.cst RLq) eR2
def eLx (s : ℚ) : PE := .add (.mul (.cst (1 / 2)) (.add (.var 0) (.var 2))) (.mul (.var 4) (.mul (.cst s) eDyP))
def eLy (s : ℚ) : PE := .sub (.mul (.cst (1 / 2)) (.add (.var 1) (.var 3))) (.mul (.var 4) (.mul (.cst s) eDxP))
def eAx : PE := .sub (.var 0) (.var 5)
def eAy : PE := .sub (.var 1) (.var 6)
def eBx : PE := .sub (.var 2) (.var 5)
def eBy : PE := .sub (.var 3) (.var 6)
def eTm (s : ℚ) : PE := .mul (.cst (2 * s)) (.var 4)
def eF1 (s : ℚ) : PE := .add (.add (.mul eAx eBx) (.mul eAy eBy)) (.mul (eTm s) (.sub (.mul eAx eBy) (.mul eAy eBx)))
def eF2 (s : ℚ) : PE := .add (.mul eAx (.add eBx (.mul (eTm s) eBy))) (.mul eAy (.sub eBy (.mul (eTm s) eBx)))
def eF3 (s : ℚ) : PE := .add (.mul eBx (.sub eAx (.mul (eTm s) eAy))) (.mul eBy (.add eAy (.mul (eTm s) eAx)))
def eD2 (s : ℚ) : PE := .sub (.add (.sq (.sub (eLx s) (.var 5))) (.sq (.sub (eLy s) (.var 6)))) (.cst THq)

/-- Leaf conditions of an inside/region tree and of a separation tree. -/
def goalEs (g : PE) : List PE := [eINF, eLOW, g]
def sepEs (s : ℚ) : List PE := [eINF, eLOW, eF1 s, eF2 s, eF3 s, eD2 s]

section ev
variable (a b c d e f g : ℝ)

lemma ev_L2 : eL2.ev (tenv a b c d e f g) = (c - a) ^ 2 + (d - b) ^ 2 := by
  simp [eL2, eDxP, eDyP, PE.ev, tenv]

lemma ev_R2 : eR2.ev (tenv a b c d e f g) = ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + e ^ 2) := by
  simp [eR2, eL2, eDxP, eDyP, PE.ev, tenv]

lemma ev_INF : eINF.ev (tenv a b c d e f g) = ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + e ^ 2) - (THq : ℝ) := by
  simp [eINF, eR2, eL2, eDxP, eDyP, PE.ev, tenv]

lemma ev_LOW : eLOW.ev (tenv a b c d e f g) = (RLq : ℝ) - ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + e ^ 2) := by
  simp [eLOW, eR2, eL2, eDxP, eDyP, PE.ev, tenv]

lemma ev_Lx (s : ℚ) : (eLx s).ev (tenv a b c d e f g) = (tipL (s : ℝ) e (a, b) (c, d)).1 := by
  simp [eLx, eDyP, PE.ev, tenv, tipL, tipN]; ring

lemma ev_Ly (s : ℚ) : (eLy s).ev (tenv a b c d e f g) = (tipL (s : ℝ) e (a, b) (c, d)).2 := by
  simp [eLy, eDxP, PE.ev, tenv, tipL, tipN]; ring

lemma ev_F (s : ℚ) :
    (eF1 s).ev (tenv a b c d e f g) = (a - f) * (c - f) + (b - g) * (d - g) + 2 * s * e * ((a - f) * (d - g) - (b - g) * (c - f)) ∧
    (eF2 s).ev (tenv a b c d e f g) = (a - f) * (c - f) + (b - g) * (d - g) + 2 * s * e * ((a - f) * (d - g) - (b - g) * (c - f)) ∧
    (eF3 s).ev (tenv a b c d e f g) = (a - f) * (c - f) + (b - g) * (d - g) + 2 * s * e * ((a - f) * (d - g) - (b - g) * (c - f)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [eF1, eF2, eF3, eAx, eAy, eBx, eBy, eTm, PE.ev, tenv] <;> ring

lemma ev_D2 (s : ℚ) : (eD2 s).ev (tenv a b c d e f g) = sqd (tipL (s : ℝ) e (a, b) (c, d)) (f, g) - (THq : ℝ) := by
  simp [eD2, eLx, eLy, eDxP, eDyP, PE.ev, tenv, tipL, tipN, sqd]; ring

end ev

/-- The separation identity: `|L - m|² - r² = a·b + 2 σ μ (a × b)`. -/
lemma sep_ident (a b c d μ s f g : ℝ) (hs : s ^ 2 = 1) :
    sqd (tipL s μ (a, b) (c, d)) (f, g) - ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + μ ^ 2) =
      (a - f) * (c - f) + (b - g) * (d - g) + 2 * s * μ * ((a - f) * (d - g) - (b - g) * (c - f)) := by
  simp only [sqd, tipL, tipN]
  linear_combination μ ^ 2 * ((c - a) ^ 2 + (d - b) ^ 2) * hs

/-- A goal tree certifies its goal. -/
lemma goal_pos (gl : PE) (t : STree) (B : List (ℚ × ℚ)) (a b c d e f g : ℝ) (hB : InB B (tenv a b c d e f g))
    (h : chkT (goalEs gl) t B = true) (r2 : ℝ) (hR : ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + e ^ 2) = r2)
    (hr : r2 < (THq : ℝ)) (hρ : (RLq : ℝ) ≤ r2) : 0 < gl.ev (tenv a b c d e f g) := by
  obtain ⟨x, hx, hp⟩ := chkT_sound _ t B _ hB h
  simp only [goalEs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [ev_INF] at hp; linarith
  · rw [ev_LOW] at hp; linarith
  · exact hp

/-- A separation tree certifies `r² < |L - G m|²`. -/
lemma sep_pos (s : ℚ) (hs : (s : ℝ) ^ 2 = 1) (t : STree) (B : List (ℚ × ℚ)) (a b c d e f g : ℝ)
    (hB : InB B (tenv a b c d e f g)) (h : chkT (sepEs s) t B = true) (r2 : ℝ)
    (hR : ((c - a) ^ 2 + (d - b) ^ 2) * (1 / 4 + e ^ 2) = r2) (hr : r2 < (THq : ℝ)) (hρ : (RLq : ℝ) ≤ r2) :
    r2 < sqd (tipL (s : ℝ) e (a, b) (c, d)) (f, g) := by
  obtain ⟨x, hx, hp⟩ := chkT_sound _ t B _ hB h
  have hid := sep_ident a b c d e (s : ℝ) f g hs
  obtain ⟨e1, e2, e3⟩ := ev_F a b c d e f g s
  simp only [sepEs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ev_INF] at hp; linarith
  · rw [ev_LOW] at hp; linarith
  · rw [e1] at hp; linarith
  · rw [e2] at hp; linarith
  · rw [e3] at hp; linarith
  · rw [ev_D2] at hp; linarith

/-! ## The tip step -/

/-- Tip-step data: lens disks `i`, `j`, tip side `sg`, meet fact `qm`, third-disk candidates `alts`, region
`X × Y`, range `[μlo, μhi]` of the tip parameter, four inside trees, four region trees, separation trees. -/
structure TipD where
  i : Fin 12
  j : Fin 12
  sg : Bool
  qm : ℕ
  alts : List (Fin 12)
  X : ℚ × ℚ
  Y : ℚ × ℚ
  μlo : ℚ
  μhi : ℚ
  ti0 : STree
  ti1 : STree
  ti2 : STree
  ti3 : STree
  tr0 : STree
  tr1 : STree
  tr2 : STree
  tr3 : STree
  tsep : List (Fin 12 × STree)
  deriving Inhabited

/-- Sign of the tip direction. -/
def sgnB (b : Bool) : ℚ := if b then 1 else -1

lemma sgnB_sq (b : Bool) : ((sgnB b : ℚ) : ℝ) ^ 2 = 1 := by cases b <;> simp [sgnB]

def tb4 (B : List (ℚ × ℚ)) (d : TipD) : List (ℚ × ℚ) := [gX B d.i, gY B d.i, gX B d.j, gY B d.j]
def tb5 (B : List (ℚ × ℚ)) (d : TipD) : List (ℚ × ℚ) := [gX B d.i, gY B d.i, gX B d.j, gY B d.j, (d.μlo, d.μhi)]
def tb7 (B : List (ℚ × ℚ)) (d : TipD) (m : Fin 12) : List (ℚ × ℚ) :=
  [gX B d.i, gY B d.i, gX B d.j, gY B d.j, (d.μlo, d.μhi), gX B m, gY B m]

def tipOK (B : List (ℚ × ℚ)) (F : List Fact) (d : TipD) : Bool :=
  decide (d.qm < F.length) && decide (d.i ∈ (F.getD d.qm default).cs) && decide (d.j ∈ (F.getD d.qm default).cs) &&
  eL2.posB (tb4 B d) && decide (0 ≤ d.μhi) &&
  (PE.sub (.mul eL2 (.cst (1 / 4 + d.μhi ^ 2))) (.cst THq)).posB (tb4 B d) &&
  (decide (d.μlo ≤ 0) || (PE.mul eL2 (.cst (1 / 4 + d.μlo ^ 2))).leB (tb4 B d) RLq) &&
  chkT (goalEs (eLx (sgnB d.sg))) d.ti0 (tb5 B d) &&
  chkT (goalEs (.sub (.cst 1) (eLx (sgnB d.sg)))) d.ti1 (tb5 B d) &&
  chkT (goalEs (eLy (sgnB d.sg))) d.ti2 (tb5 B d) &&
  chkT (goalEs (.sub (.cst 1) (eLy (sgnB d.sg)))) d.ti3 (tb5 B d) &&
  (decide (d.X.1 ≤ 0) || chkT (goalEs (.sub (eLx (sgnB d.sg)) (.cst d.X.1))) d.tr0 (tb5 B d)) &&
  (decide (1 ≤ d.X.2) || chkT (goalEs (.sub (.cst d.X.2) (eLx (sgnB d.sg)))) d.tr1 (tb5 B d)) &&
  (decide (d.Y.1 ≤ 0) || chkT (goalEs (.sub (eLy (sgnB d.sg)) (.cst d.Y.1))) d.tr2 (tb5 B d)) &&
  (decide (1 ≤ d.Y.2) || chkT (goalEs (.sub (.cst d.Y.2) (eLy (sgnB d.sg)))) d.tr3 (tb5 B d)) &&
  d.tsep.all (fun p => chkT (sepEs (sgnB d.sg)) p.2 (tb7 B d p.1)) &&
  allFin (fun m => decide (m = d.i) || decide (m = d.j) || decide (m ∈ d.alts) || d.tsep.any (fun p => decide (p.1 = m)))

/-- The new fact: the tip, with contacts `i`, `j` and one of `alts`. -/
def tipFact (d : TipD) : Fact := mkFact d.X d.Y [d.i, d.j] d.alts

/-- **Soundness of the tip step.** -/
theorem tip_fact_sound (B : List (ℚ × ℚ)) (F : List Fact) (d : TipD) (h : tipOK B F d = true) {r : ℝ}
    {G : Fin 12 → Pt} (hG : LCover r G) (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ)) (hρ : (RLq : ℝ) ≤ r ^ 2)
    (hF : ∀ f ∈ F, f.holds r G) : (tipFact d).holds r G := by
  simp only [tipOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hi⟩, hj⟩, hl2⟩, hμh0⟩, hμh⟩, hμl⟩, hti0⟩, hti1⟩, hti2⟩, hti3⟩, htr0⟩, htr1⟩, htr2⟩,
    htr3⟩, hsepT⟩, hcov⟩ := h
  -- the two disks meet
  obtain ⟨P, -, -, hPc, -⟩ := hF _ (getD_mem F d.qm hq)
  have hmeet := same_disk (G d.i) (G d.j) P (r ^ 2) (by rw [sqd_comm]; exact hPc d.i hi)
    (by rw [sqd_comm]; exact hPc d.j hj)
  set a := (G d.i).1
  set b := (G d.i).2
  set c := (G d.j).1
  set e := (G d.j).2
  have hGi : G d.i = (a, b) := rfl
  have hGj : G d.j = (c, e) := rfl
  have hl : (c - a) ^ 2 + (e - b) ^ 2 ≤ 4 * r ^ 2 := by
    have : sqd (G d.i) (G d.j) = (c - a) ^ 2 + (e - b) ^ 2 := by rw [hGi, hGj]; unfold sqd; ring
    linarith
  have hB4 : InB (tb4 B d) (tenv a b c e 0 0 0) :=
    inB4 (gX_sound hB d.i) (gY_sound hB d.i) (gX_sound hB d.j) (gY_sound hB d.j)
  have hl0 : 0 < (c - a) ^ 2 + (e - b) ^ 2 := by
    have := PE.posB_sound _ _ hB4 _ hl2
    rwa [ev_L2] at this
  set σ : ℝ := ((sgnB d.sg : ℚ) : ℝ) with hσd
  have hσ : σ ^ 2 = 1 := sgnB_sq d.sg
  obtain ⟨μ, hμ0, hμl2, hLi, hLj, hexi, hexj⟩ := lens_tip r σ hσ (G d.i) (G d.j) hl0 hl
  have hR : ((c - a) ^ 2 + (e - b) ^ 2) * (1 / 4 + μ ^ 2) = r ^ 2 := by
    have : μ ^ 2 * ((c - a) ^ 2 + (e - b) ^ 2) = r ^ 2 - ((c - a) ^ 2 + (e - b) ^ 2) / 4 := hμl2
    linarith
  -- range of the tip parameter
  have hμhi : μ ≤ (d.μhi : ℝ) := by
    have hp := PE.posB_sound _ _ hB4 _ hμh
    simp only [PE.ev] at hp
    rw [ev_L2] at hp
    push_cast at hp
    have h0 : (0 : ℝ) ≤ d.μhi := by exact_mod_cast hμh0
    by_contra hc
    push Not at hc
    have : (d.μhi : ℝ) ^ 2 < μ ^ 2 := by nlinarith
    nlinarith
  have hμlo : (d.μlo : ℝ) ≤ μ := by
    rcases hμl with h | h
    · have : (d.μlo : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have hp := PE.leB_sound _ _ hB4 _ _ h
      simp only [PE.ev] at hp
      rw [ev_L2] at hp
      push_cast at hp
      by_contra hc
      push Not at hc
      have : μ ^ 2 < (d.μlo : ℝ) ^ 2 := by nlinarith
      nlinarith
  have hB5 : InB (tb5 B d) (tenv a b c e μ 0 0) :=
    inB5 (gX_sound hB d.i) (gY_sound hB d.i) (gX_sound hB d.j) (gY_sound hB d.j) ⟨hμlo, hμhi⟩
  set L := tipL σ μ (G d.i) (G d.j) with hLd
  have hLx : (eLx (sgnB d.sg)).ev (tenv a b c e μ 0 0) = L.1 := by rw [ev_Lx]
  have hLy : (eLy (sgnB d.sg)).ev (tenv a b c e μ 0 0) = L.2 := by rw [ev_Ly]
  have gp := fun gl t (ht : chkT (goalEs gl) t (tb5 B d) = true) =>
    goal_pos gl t (tb5 B d) a b c e μ 0 0 hB5 ht (r ^ 2) hR hr hρ
  have q0 : 0 < L.1 := by have := gp _ _ hti0; rwa [hLx] at this
  have q1 : L.1 < 1 := by have := gp _ _ hti1; simp only [PE.ev] at this; rw [hLx] at this; push_cast at this; linarith
  have q2 : 0 < L.2 := by have := gp _ _ hti2; rwa [hLy] at this
  have q3 : L.2 < 1 := by have := gp _ _ hti3; simp only [PE.ev] at this; rw [hLy] at this; push_cast at this; linarith
  -- region
  have rX : InI d.X L.1 := by
    constructor
    · rcases htr0 with h | h
      · have : (d.X.1 : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      · have := gp _ _ h; simp only [PE.ev] at this; rw [hLx] at this; linarith
    · rcases htr1 with h | h
      · have : (1 : ℝ) ≤ d.X.2 := by exact_mod_cast h
        linarith
      · have := gp _ _ h; simp only [PE.ev] at this; rw [hLx] at this; linarith
  have rY : InI d.Y L.2 := by
    constructor
    · rcases htr2 with h | h
      · have : (d.Y.1 : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      · have := gp _ _ h; simp only [PE.ev] at this; rw [hLy] at this; linarith
    · rcases htr3 with h | h
      · have : (1 : ℝ) ≤ d.Y.2 := by exact_mod_cast h
        linarith
      · have := gp _ _ h; simp only [PE.ev] at this; rw [hLy] at this; linarith
  -- separations
  have hsep : ∀ m, m ≠ d.i → m ≠ d.j → m ∉ d.alts → r ^ 2 < sqd L (G m) := by
    intro m hmi hmj hma
    have e := allFin_sound hcov m
    simp only [Bool.or_eq_true, decide_eq_true_eq, hmi, hmj, hma, false_or, List.any_eq_true] at e
    obtain ⟨p, hp, rfl⟩ := e
    have hB7 : InB (tb7 B d p.1) (tenv a b c e μ (G p.1).1 (G p.1).2) :=
      inB7 (gX_sound hB d.i) (gY_sound hB d.i) (gX_sound hB d.j) (gY_sound hB d.j) ⟨hμlo, hμhi⟩
        (gX_sound hB p.1) (gY_sound hB p.1)
    exact sep_pos (sgnB d.sg) (sgnB_sq d.sg) p.2 _ a b c e μ _ _ hB7 (hsepT p hp) (r ^ 2) hR hr hρ
  obtain ⟨al, hal, hcl⟩ := tip_witness_alts hG.cover d.i d.j d.alts L (tipN σ (G d.i) (G d.j)) ⟨q0, q1, q2, q3⟩
    hexi hexj hsep
  refine mkFact_holds r G d.X d.Y [d.i, d.j] d.alts L rX rY ?_ ⟨al, hal, hcl⟩
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact le_of_eq hLi
  · exact le_of_eq hLj

end P12
