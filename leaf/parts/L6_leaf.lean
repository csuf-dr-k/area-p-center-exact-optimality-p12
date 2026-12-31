/-!
# Far-field leaf checker (step S0012): certificates and the leaf theorem

A leaf certificate is a tree:

* `step s c`: check step `s` against the box and the facts so far, append its fact, continue with `c`;
* `split q c1 c2`: fact `q` has alternatives `a :: b :: rest`; `c1` continues with the fact refined to contact `a`,
  `c2` with the alternatives `b :: rest`;
* `dual x0 cs`: a dual certificate (`dual_sound`) over the variables `envG G` (0..23) and the fact points
  (`24 + 2 q`, `25 + 2 q`), contact `(k, q, μ)` meaning that fact `q` lies in the disk of `G k`.

The facts start with the nine anchors (`LCover.anc`).  **`leaf_sound`**: if `chkLeaf B c = true`, no labeled
covering `G` with `r² < 0.0409155354` has its 24 coordinates in the box `B`.

Own code (2026-12-12).  No `sorry`, no `admit`, no `axiom`, no `native_decide`.

Port to p = 12 by `leaf/port_parts.py` of `Research/ExactOptimalityP11/leaf/parts/L6_leaf.lean` (own code, p = 11): twelve centers, ten anchors, thresholds of p = 12.
-/

namespace P12

/-! ## Steps -/

inductive Step
  | fix (px py : ℚ) (f : Fin 12)
  | seg (i j : Fin 12) (ts : List ℚ)
  | side (d : SideD)
  | tip (d : TipD)
  deriving Inhabited

def Step.ok (B : List (ℚ × ℚ)) (F : List Fact) : Step → Bool
  | .fix px py f => fixOK B px py f
  | .seg i j ts => segOK0 B i j ts
  | .side d => sideOK B F d
  | .tip d => tipOK B F d

def Step.out (B : List (ℚ × ℚ)) : Step → Fact
  | .fix px py f => ⟨(px, px), (py, py), [f], []⟩
  | .seg i j _ => segFact B i j
  | .side d => sideFact d
  | .tip d => tipFact d

theorem Step.sound (B : List (ℚ × ℚ)) (F : List Fact) (s : Step) (h : s.ok B F = true) {r : ℝ}
    {G : Fin 12 → Pt} (hG : LCover r G) (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ))
    (hρ : (RLq : ℝ) ≤ r ^ 2) (hF : ∀ f ∈ F, f.holds r G) : (s.out B).holds r G := by
  cases s with
  | fix px py f =>
    refine ⟨((px : ℝ), (py : ℝ)), ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩, ?_, Or.inl rfl⟩
    intro k hk
    simp only [Step.out, List.mem_singleton] at hk
    subst hk
    exact fix_sound B px py k h hG.cover hB hr
  | seg i j ts => exact seg_fact_sound B i j ts h hG hB hr
  | side d => exact side_fact_sound B F d h hG hB hr hρ hF
  | tip d => exact tip_fact_sound B F d h hG hB hr hρ hF

/-! ## Dual leaves -/

/-- A dual contact: fact `q` lies in the disk of `G k`, weight `μ`. -/
structure DCt where
  k : Fin 12
  q : ℕ
  μ : ℚ
  deriving Inhabited

def DCt.toDC (c : DCt) : DC := ⟨c.k.val, 24 + 2 * c.q, c.μ⟩

/-- Boxes of the fact points. -/
def fbox : List Fact → List (ℚ × ℚ)
  | [] => []
  | f :: fs => f.X :: f.Y :: fbox fs

def dualLeaf (B : List (ℚ × ℚ)) (F : List Fact) (x0 : List ℚ) (cs : List DCt) : Bool :=
  cs.all (fun c => decide (c.q < F.length) && decide (c.k ∈ (F.getD c.q default).cs)) &&
    dualOK (B ++ fbox F) x0 (cs.map DCt.toDC) THq

lemma fbox_even : ∀ (F : List Fact) (q : ℕ),
    (fbox F).getD (2 * q) (0, 0) = if q < F.length then (F.getD q default).X else (0, 0)
  | [], q => by simp [fbox]
  | f :: fs, 0 => by simp [fbox]
  | f :: fs, q + 1 => by
    have ih := fbox_even fs q
    have e : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
    rw [e]
    simp only [fbox, List.getD_cons_succ, ih, List.length_cons, List.getD_cons_succ]
    by_cases hq : q < fs.length
    · simp [hq]
    · simp [hq]

lemma fbox_odd : ∀ (F : List Fact) (q : ℕ),
    (fbox F).getD (2 * q + 1) (0, 0) = if q < F.length then (F.getD q default).Y else (0, 0)
  | [], q => by simp [fbox]
  | f :: fs, 0 => by simp [fbox]
  | f :: fs, q + 1 => by
    have ih := fbox_odd fs q
    have e : 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 := by ring
    rw [e]
    simp only [fbox, List.getD_cons_succ, ih, List.length_cons, List.getD_cons_succ]
    by_cases hq : q < fs.length
    · simp [hq]
    · simp [hq]

theorem dualLeaf_sound (B : List (ℚ × ℚ)) (hB24 : B.length = 24) (F : List Fact) (x0 : List ℚ) (cs : List DCt)
    (h : dualLeaf B F x0 cs = true) {r : ℝ} {G : Fin 12 → Pt} (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ))
    (hF : ∀ f ∈ F, f.holds r G) : False := by
  simp only [dualLeaf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcs, hd⟩ := h
  have hex : ∀ q : ℕ, ∃ P : Pt, (q < F.length → InI (F.getD q default).X P.1 ∧ InI (F.getD q default).Y P.2 ∧
      ∀ k ∈ (F.getD q default).cs, sqd P (G k) ≤ r ^ 2) ∧ (F.length ≤ q → P = (0, 0)) := by
    intro q
    by_cases hq : q < F.length
    · obtain ⟨P, h1, h2, h3, -⟩ := hF _ (getD_mem F q hq)
      exact ⟨P, fun _ => ⟨h1, h2, h3⟩, fun h => absurd hq (not_lt.mpr h)⟩
    · exact ⟨(0, 0), fun h => absurd h hq, fun _ => rfl⟩
  choose P hP using hex
  set y : ℕ → ℝ := fun v => if v < 24 then envG G v else
    if (v - 24) % 2 = 0 then (P ((v - 24) / 2)).1 else (P ((v - 24) / 2)).2 with hyd
  have hy1 : ∀ q, y (24 + 2 * q) = (P q).1 := by
    intro q
    simp only [hyd]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (24 + 2 * q - 24) / 2 = q by omega]
  have hy2 : ∀ q, y (24 + 2 * q + 1) = (P q).2 := by
    intro q
    simp only [hyd]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (24 + 2 * q + 1 - 24) / 2 = q by omega]
  have hy3 : ∀ k : Fin 12, y (2 * k.val) = (G k).1 ∧ y (2 * k.val + 1) = (G k).2 := by
    intro k
    have hk := k.isLt
    simp only [hyd]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), envG_fst, envG_snd]
    exact ⟨rfl, rfl⟩
  have hy : InB (B ++ fbox F) y := by
    intro v
    by_cases hv : v < 24
    · rw [List.getD_append _ _ _ _ (by omega)]
      have : y v = envG G v := by simp only [hyd]; rw [ite_eq_left hv]
      rw [this]
      exact hB v
    · rw [List.getD_append_right _ _ _ _ (by omega), hB24]
      obtain ⟨q, hq⟩ : ∃ q, v - 24 = 2 * q ∨ v - 24 = 2 * q + 1 := ⟨(v - 24) / 2, by omega⟩
      rcases hq with hq | hq
      · rw [hq, fbox_even]
        have hv' : v = 24 + 2 * q := by omega
        rw [hv', hy1]
        by_cases hql : q < F.length
        · rw [ite_eq_left hql]; exact ((hP q).1 hql).1
        · rw [ite_eq_right hql, (hP q).2 (not_lt.mp hql)]; simp
      · rw [hq, fbox_odd]
        have hv' : v = 24 + 2 * q + 1 := by omega
        rw [hv', hy2]
        by_cases hql : q < F.length
        · rw [ite_eq_left hql]; exact ((hP q).1 hql).2.1
        · rw [ite_eq_right hql, (hP q).2 (not_lt.mp hql)]; simp
  apply dual_sound (B ++ fbox F) x0 (cs.map DCt.toDC) THq hd y hy (r ^ 2) hr.le
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨hq, hk⟩ := hcs c' hc'
  have e1 := hy1 c'.q
  have e2 := hy2 c'.q
  obtain ⟨e3, e4⟩ := hy3 c'.k
  have hs := ((hP c'.q).1 hq).2.2 c'.k hk
  simp only [cval, DCt.toDC]
  rw [e1, e2, e3, e4]
  exact hs

/-! ## Certificate trees -/

inductive Cert
  | dual (x0 : List ℚ) (cs : List DCt)
  | step (s : Step) (c : Cert)
  | split (q : ℕ) (c1 c2 : Cert)
  deriving Inhabited

/-- The fact refined to its first alternative. -/
def splitL (f : Fact) (a : Fin 12) : Fact := ⟨f.X, f.Y, f.cs ++ [a], []⟩

def chk (B : List (ℚ × ℚ)) : List Fact → Cert → Bool
  | F, .dual x0 cs => dualLeaf B F x0 cs
  | F, .step s c => s.ok B F && chk B (F ++ [s.out B]) c
  | F, .split q c1 c2 =>
    decide (q < F.length) &&
    match (F.getD q default).alts with
    | a :: b :: rest => chk B (F ++ [splitL (F.getD q default) a]) c1 &&
        chk B (F ++ [mkFact (F.getD q default).X (F.getD q default).Y (F.getD q default).cs (b :: rest)]) c2
    | _ => false

lemma holds_append {r : ℝ} {G : Fin 12 → Pt} (F : List Fact) (f : Fact) (hF : ∀ g ∈ F, g.holds r G)
    (hf : f.holds r G) : ∀ g ∈ F ++ [f], g.holds r G := by
  intro g hg
  rw [List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact hF g hg
  · exact hf

theorem chk_sound (B : List (ℚ × ℚ)) (hB24 : B.length = 24) {r : ℝ} {G : Fin 12 → Pt} (hG : LCover r G)
    (hB : InB B (envG G)) (hr : r ^ 2 < (THq : ℝ)) (hρ : (RLq : ℝ) ≤ r ^ 2) :
    ∀ (c : Cert) (F : List Fact), chk B F c = true → (∀ f ∈ F, f.holds r G) → False
  | .dual x0 cs, F, h, hF => dualLeaf_sound B hB24 F x0 cs h hB hr hF
  | .step s c, F, h, hF => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound B hB24 hG hB hr hρ c _ h.2 (holds_append F _ hF (Step.sound B F s h.1 hG hB hr hρ hF))
  | .split q c1 c2, F, h, hF => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, h⟩ := h
    obtain ⟨P, hPX, hPY, hPc, hPa⟩ := hF _ (getD_mem F q hq)
    generalize ha : (F.getD q default).alts = al at h hPa
    match al, h, hPa with
    | [], h, _ => simp at h
    | [_], h, _ => simp at h
    | a :: b :: rest, h, hPa =>
      simp only [Bool.and_eq_true] at h
      rcases hPa with hPa | ⟨x, hx, hxc⟩
      · simp at hPa
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · refine chk_sound B hB24 hG hB hr hρ c1 _ h.1 (holds_append F _ hF ⟨P, hPX, hPY, ?_, Or.inl rfl⟩)
          intro k hk
          simp only [splitL, List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact hPc k hk
          · exact hxc
        · exact chk_sound B hB24 hG hB hr hρ c2 _ h.2
            (holds_append F _ hF (mkFact_holds r G _ _ _ _ P hPX hPY hPc ⟨x, hx, hxc⟩))

/-! ## Anchors and the leaf theorem -/

def ancF (k : Fin 12) : Fact := ⟨((anchorQ k).1, (anchorQ k).1), ((anchorQ k).2, (anchorQ k).2), [k], []⟩

def ancFacts : List Fact := [ancF 0, ancF 1, ancF 2, ancF 3, ancF 4, ancF 5, ancF 6, ancF 7, ancF 8, ancF 9]

lemma ancFacts_hold {r : ℝ} {G : Fin 12 → Pt} (hG : LCover r G) : ∀ f ∈ ancFacts, f.holds r G := by
  have key : ∀ k : Fin 12, k.val < 10 → (ancF k).holds r G := fun k hk =>
    ⟨anchor k, ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩, by
      intro m hm
      simp only [ancF, List.mem_singleton] at hm
      subst hm
      exact hG.anc m hk, Or.inl rfl⟩
  intro f hf
  simp only [ancFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact key _ (by decide)

/-- The leaf check. -/
def chkLeaf (B : List (ℚ × ℚ)) (c : Cert) : Bool := decide (B.length = 24) && chk B ancFacts c

lemma THq_eq : ((THq : ℚ) : ℝ) = 409155354 / 10000000000 := by simp [THq]
lemma RLq_eq : ((RLq : ℚ) : ℝ) = 26717 / 800000 := by simp [RLq]

/-- **Leaf soundness.**  A box `B` of the 24 center coordinates whose certificate passes `chkLeaf` contains no
labeled covering of `Q` by 12 disks of radius `r` with `r² < 0.0409155354`. -/
theorem leaf_sound (B : List (ℚ × ℚ)) (c : Cert) (h : chkLeaf B c = true) (r : ℝ) (G : Fin 12 → Pt)
    (hG : LCover r G) (hr : r ^ 2 < 409155354 / 10000000000) (hB : InB B (envG G)) : False := by
  simp only [chkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  have hρ : ((RLq : ℚ) : ℝ) ≤ r ^ 2 := by rw [RLq_eq]; exact pigeon_r G r hG.cover
  exact chk_sound B h.1 hG hB (by rw [THq_eq]; exact hr) hρ c ancFacts h.2 (ancFacts_hold hG)

end P12
