/-!
# p = 12: exact optimality of the twelve-disk covering of the unit square — definitions

`Pt`, `sqd`, `Q`, `Cover`, `Feas`, `rho` are verbatim copies of the conventions of
`Research/ExactOptimalityP11/parts/A_defs.lean` (namespace `P11` there; itself a copy of p = 9 /
`QHMain.lean`).

The candidate system `sysR` is the 45-variable system of the handoff (`docs/02`), written directly from its
description (journal entry SPEC_READY): unknowns `z 0 … z 11` (representative centers `F0 … F5`, x then y),
`z 12 = t = R²`, `z 13 … z 23` (free witness coordinates), `z 24 … z 44` (representative contact weights).
The incidence data `ctc` (contacts) and `fwc` (free witness coordinates) are copied from the handoff file
`data/candidate.json`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P12

open Set Filter Topology

/-- Points of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sqd (u v : Pt) : ℝ := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The closed unit square `[0,1]²`. -/
def Q : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}

/-- `F` covers `S` with closed disks of radius `r`. -/
def Cover {p : ℕ} (S : Set Pt) (F : Fin p → Pt) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v ∈ S, ∃ i, sqd v (F i) ≤ r ^ 2

/-- Feasible radii, centers constrained to `Q`. -/
def Feas (p : ℕ) (S : Set Pt) : Set ℝ :=
  {r | ∃ F : Fin p → Pt, (∀ i, F i ∈ Q) ∧ Cover S F r}

/-- The p-center radius of `S` (centers in `Q`). -/
noncomputable def rho (p : ℕ) (S : Set Pt) : ℝ := sInf (Feas p S)

lemma sqd_nonneg (u v : Pt) : 0 ≤ sqd u v := by unfold sqd; positivity

/-! ## The candidate system (handoff `docs/02`) -/

/-- Coordinate `j` of a point (`j = 0`: first coordinate, `j = 1`: second). -/
def crd (p : Pt) (j : Fin 2) : ℝ := if j = 0 then p.1 else p.2

/-- The twelve centers of `z`: `F i = (z (2i), z (2i+1))` for `i < 6` and `F (i+6) = 1 - F i`
(central inversion). -/
def cz (z : Fin 45 → ℝ) : Fin 12 → Pt :=
  ![(z 0, z 1), (z 2, z 3), (z 4, z 5), (z 6, z 7), (z 8, z 9), (z 10, z 11),
    (1 - z 0, 1 - z 1), (1 - z 2, 1 - z 3), (1 - z 4, 1 - z 5), (1 - z 6, 1 - z 7),
    (1 - z 8, 1 - z 9), (1 - z 10, 1 - z 11)]

/-- The ten representative witnesses `W0 … W9`: fixed coordinates `0`/`1`, free coordinates
`z 13 … z 23` in representative order, first coordinate before second. -/
def wz (z : Fin 45 → ℝ) : Fin 10 → Pt :=
  ![(0, 0), (0, z 13), (0, z 14), (0, 1), (z 15, 1), (z 16, 0), (z 17, z 18), (z 19, z 20),
    (z 21, 0), (z 22, z 23)]

/-- The 21 representative contacts `(witness, center)`, in the handoff contact order. -/
def ctc : Fin 21 → Fin 10 × Fin 12 :=
  ![(0, 9), (1, 4), (1, 9), (2, 0), (2, 4), (3, 0), (4, 0), (4, 1), (5, 8), (5, 9), (6, 0), (6, 1),
    (6, 5), (7, 4), (7, 5), (7, 8), (8, 7), (8, 8), (9, 5), (9, 8), (9, 11)]

/-- The 11 free witness coordinates `(witness, axis)`, in the order of the unknowns `z 13 … z 23`. -/
def fwc : Fin 11 → Fin 10 × Fin 2 :=
  ![(1, 1), (2, 1), (4, 0), (5, 0), (6, 0), (6, 1), (7, 0), (7, 1), (8, 0), (9, 0), (9, 1)]

/-- The weight of contact `e` is the unknown `z (24 + e)`. -/
def wgt (z : Fin 45 → ℝ) (e : Fin 21) : ℝ := z ⟨24 + e.val, by omega⟩

/-- Sign of a center in the folded force balance: `+1` for `F0 … F5`, `-1` for the inverted ones. -/
def sgn (l : Fin 12) : ℝ := if l.val < 6 then 1 else -1

/-- Contact equation `‖F_i - W_k‖² - t` for contact `e = (k, i)`. -/
def eqC (z : Fin 45 → ℝ) (e : Fin 21) : ℝ := sqd (cz z (ctc e).2) (wz z (ctc e).1) - z 12

/-- Folded force balance at representative center `i`, coordinate `j`: the sum over contacts `(k, l)`
with `l ≡ i (mod 6)` of `w (F_l[j] - W_k[j]) sgn(l)`. -/
def eqF (z : Fin 45 → ℝ) (i : Fin 6) (j : Fin 2) : ℝ :=
  ∑ e : Fin 21, if (ctc e).2.val % 6 = i.val then
    wgt z e * (crd (cz z (ctc e).2) j - crd (wz z (ctc e).1) j) * sgn (ctc e).2 else 0

/-- Force balance at the free coordinate `f = (k, j)` of witness `k`: the sum over contacts `(k, i)`
of `w (W_k[j] - F_i[j])`. -/
def eqW (z : Fin 45 → ℝ) (f : Fin 11) : ℝ :=
  ∑ e : Fin 21, if (ctc e).1 = (fwc f).1 then
    wgt z e * (crd (wz z (fwc f).1) (fwc f).2 - crd (cz z (ctc e).2) (fwc f).2) else 0

/-- Normalization `∑ w = 1`. -/
def eqN (z : Fin 45 → ℝ) : ℝ := (∑ e : Fin 21, wgt z e) - 1

/-- The 45 equations, in the handoff order: 21 contact equations, 12 folded center equations
(center `i`, coordinate `j` at index `21 + 2 i + j`), 11 witness equations, normalization. -/
def sysR (z : Fin 45 → ℝ) (n : Fin 45) : ℝ :=
  if h : n.val < 21 then eqC z ⟨n.val, h⟩
  else if h2 : n.val < 33 then eqF z ⟨(n.val - 21) / 2, by omega⟩ ⟨(n.val - 21) % 2, by omega⟩
  else if h3 : n.val < 44 then eqW z ⟨n.val - 33, by omega⟩
  else eqN z

end P12
