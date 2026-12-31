/-!
# Claim C0: the 45-variable system has exactly one solution in the box

Newton-type contraction `Phi x = x - B sys(x)` on the closed sup-norm box `Bx` (center `mL / 10^40`,
half-width `10^-35`), with the integer data of `C_rootdata.lean`.  Structure as in
`Research/ExactOptimalityP11/parts/C_root.lean` (Banach fixed point via `ContractingWith`), but the
estimates are generic (`C_qpoly.lean`) and every numerical inequality is a kernel-checked integer
computation:

* `chkA`: `‖I - B J0‖∞ + 10^-35 ‖B‖·(deviation weights) ≤ q = 10^-10` (contraction on the box);
* `chkC`: `‖I - J0 B‖∞ ≤ 10^-9` (so `B` is injective);
* `chkR`: `‖B sys(center)‖∞ ≤ 10^-40` (residual), and `q·10^-35 + 10^-40 ≤ 10^-35`.
-/

namespace P12

/-! ## Data access -/

def mN (n : ℕ) : ℤ := mL.getD n 0
def bN (i k : ℕ) : ℤ := (BL.getD i []).getD k 0
def JN (k l : ℕ) : ℤ := (JL.getD k []).getD l 0
def Pr (k : ℕ) : List QT := PrL.getD k []

lemma mL_len : mL.length = 45 := by decide

lemma mN_ge (n : ℕ) (h : 45 ≤ n) : mN n = 0 := by
  unfold mN; rw [List.getD_eq_default]; rw [mL_len]; exact h

/-! ## Kernel-checked integer certificates -/

/-- Row `i` of `|I - B J0|` summed, scaled by `10^52`. -/
def rowA (i : ℕ) : ℤ :=
  ((List.range 45).map fun l =>
    |(if i = l then (10 : ℤ) ^ 52 else 0) - ((List.range 45).map fun k => bN i k * JN k l).sum|).sum

/-- Row `i` of `|B|` weighted by the total deviation weights, scaled by `10^12`. -/
def rowB (i : ℕ) : ℤ := ((List.range 45).map fun k => |bN i k| * qds (Pr k)).sum

/-- Row `i` of `|I - J0 B|` summed, scaled by `10^52`. -/
def rowC (i : ℕ) : ℤ :=
  ((List.range 45).map fun l =>
    |(if i = l then (10 : ℤ) ^ 52 else 0) - ((List.range 45).map fun k => JN i k * bN k l).sum|).sum

/-- Row `i` of `B sys(center)`, scaled by `10^92`. -/
def resN (i : ℕ) : ℤ := ((List.range 45).map fun k => bN i k * qevN mN (10 ^ 40) (Pr k)).sum

def chkOK : Bool := (List.range 45).all fun k => qok 45 (Pr k)
def chkJ : Bool := (List.range 45).all fun k => (List.range 45).all fun l =>
  decide (JN k l = qslN mN (10 ^ 40) l (Pr k))
def chkA : Bool := (List.range 45).all fun i => decide (rowA i + 10 ^ 5 * rowB i ≤ 10 ^ 42)
def chkC : Bool := (List.range 45).all fun i => decide (rowC i ≤ 10 ^ 43)
def chkR : Bool := (List.range 45).all fun i => decide (|resN i| ≤ 10 ^ 52)

lemma chkOK_ok : chkOK = true := by decide +kernel
lemma chkJ_ok : chkJ = true := by decide +kernel
lemma chkA_ok : chkA = true := by decide +kernel
lemma chkC_ok : chkC = true := by decide +kernel
lemma chkR_ok : chkR = true := by decide +kernel

lemma all_range {p : ℕ → Bool} (h : (List.range 45).all p = true) (i : Fin 45) : p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 i.2)

lemma Pr_ok (k : Fin 45) : qok 45 (Pr k) = true := all_range chkOK_ok k

lemma JN_eq (k l : Fin 45) : JN k l = qslN mN (10 ^ 40) l (Pr k) := by
  have h := all_range chkJ_ok k
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h l l.2

lemma rowAB_le (i : Fin 45) : rowA i + 10 ^ 5 * rowB i ≤ 10 ^ 42 := by
  have h := all_range chkA_ok i
  simpa using h

lemma rowC_le (i : Fin 45) : rowC i ≤ 10 ^ 43 := by
  have h := all_range chkC_ok i
  simpa using h

lemma resN_le (i : Fin 45) : |resN i| ≤ 10 ^ 52 := by
  have h := all_range chkR_ok i
  simpa using h

/-! ## The box, the environment and the system as term lists -/

noncomputable def mR (i : Fin 45) : ℝ := (mN i : ℝ) / 10 ^ 40

/-- The closed isolating box, half-width `10⁻³⁵` in every coordinate. -/
def Bx : Set (Fin 45 → ℝ) := {x | ∀ i, |x i - mR i| ≤ 1 / 10 ^ 35}

/-- Variables `0 … 44` of a point, `0` beyond. -/
noncomputable def env (x : Fin 45 → ℝ) (n : ℕ) : ℝ := if h : n < 45 then x ⟨n, h⟩ else 0

/-- The system as term lists. -/
noncomputable def sys (x : Fin 45 → ℝ) (k : Fin 45) : ℝ := qev (env x) (Pr k)

noncomputable def Bq (i k : Fin 45) : ℝ := (bN i k : ℝ) / 10 ^ 12

lemma env_fin (x : Fin 45 → ℝ) (i : Fin 45) : env x i = x i := by simp [env]

lemma env_mR : env mR = fun n => (mN n : ℝ) / ((10 ^ 40 : ℤ) : ℝ) := by
  funext n
  unfold env mR
  split_ifs with h
  · norm_num
  · rw [mN_ge n (by omega)]; simp

lemma env_dev (x : Fin 45 → ℝ) (hx : x ∈ Bx) (n : ℕ) : |env x n - env mR n| ≤ 1 / 10 ^ 35 := by
  unfold env
  split_ifs with h
  · exact hx ⟨n, h⟩
  · simp

lemma mem_Bx_iff (x : Fin 45 → ℝ) :
    x ∈ Bx ↔ ∀ i, mR i - 1 / 10 ^ 35 ≤ x i ∧ x i ≤ mR i + 1 / 10 ^ 35 := by
  show (∀ i, |x i - mR i| ≤ 1 / 10 ^ 35) ↔ _
  simp only [abs_le]
  constructor
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]

/-- Slope coefficients at the center are the Jacobian data. -/
lemma sl_center (k l : Fin 45) :
    qsl (env mR) (env mR) l (Pr k) = (JN k l : ℝ) / 10 ^ 40 := by
  rw [env_mR, qsl_cast mN (10 ^ 40) (by norm_num) l (Pr k), ← JN_eq k l]
  push_cast; ring

/-- The exact slope identity `sys x - sys y = S(x,y) (x - y)`. -/
lemma slope (x y : Fin 45 → ℝ) (k : Fin 45) :
    sys x k - sys y k = ∑ l : Fin 45, qsl (env x) (env y) l (Pr k) * (x l - y l) := by
  rw [sys, sys, qev_sub (env x) (env y) 45 (Pr k) (Pr_ok k), Finset.sum_range]
  simp only [env_fin]

/-! ## The contraction -/

/-- The Newton-type map. -/
noncomputable def Phi (x : Fin 45 → ℝ) : Fin 45 → ℝ := fun i => x i - ∑ k, Bq i k * sys x k

/-- Entries of `I - B S(x,y)`. -/
noncomputable def Mx (x y : Fin 45 → ℝ) (i l : Fin 45) : ℝ :=
  (if i = l then 1 else 0) - ∑ k, Bq i k * qsl (env x) (env y) l (Pr k)

/-- Entries of `I - B J0`. -/
noncomputable def M0 (i l : Fin 45) : ℝ :=
  (if i = l then 1 else 0) - ∑ k, Bq i k * qsl (env mR) (env mR) l (Pr k)

lemma Phi_diff (x y : Fin 45 → ℝ) (i : Fin 45) :
    Phi x i - Phi y i = ∑ l, Mx x y i l * (x l - y l) := by
  have h1 : Phi x i - Phi y i = (x i - y i) - ∑ k, Bq i k * (sys x k - sys y k) := by
    simp only [Phi, mul_sub, Finset.sum_sub_distrib]; ring
  have h2 : ∑ l, Mx x y i l * (x l - y l)
      = ∑ l, (if i = l then (1 : ℝ) else 0) * (x l - y l)
        - ∑ l : Fin 45, ∑ k : Fin 45, Bq i k * qsl (env x) (env y) l (Pr k) * (x l - y l) := by
    simp only [Mx, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have h3 : ∑ l : Fin 45, (if i = l then (1 : ℝ) else 0) * (x l - y l) = x i - y i := by simp
  have h4 : ∑ k, Bq i k * (sys x k - sys y k)
      = ∑ l : Fin 45, ∑ k : Fin 45, Bq i k * qsl (env x) (env y) l (Pr k) * (x l - y l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [slope, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h1, h2, h3, h4]

lemma Mx_dev (x y : Fin 45 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) (i l : Fin 45) :
    |Mx x y i l - M0 i l| ≤ 1 / 10 ^ 35 * ∑ k, |Bq i k| * (qdv l (Pr k) : ℝ) := by
  have e : Mx x y i l - M0 i l = -∑ k, Bq i k *
      (qsl (env x) (env y) l (Pr k) - qsl (env mR) (env mR) l (Pr k)) := by
    simp only [Mx, M0, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  calc |Bq i k| * |qsl (env x) (env y) l (Pr k) - qsl (env mR) (env mR) l (Pr k)|
      ≤ |Bq i k| * (1 / 10 ^ 35 * (qdv l (Pr k) : ℝ)) :=
        mul_le_mul_of_nonneg_left (qsl_dev _ _ _ _ (env_dev x hx) (env_dev y hy) l (Pr k))
          (abs_nonneg _)
    _ = 1 / 10 ^ 35 * (|Bq i k| * (qdv l (Pr k) : ℝ)) := by ring

lemma ind_eq (i l : Fin 45) :
    (if i = l then (1 : ℝ) else 0) = (if (i : ℕ) = (l : ℕ) then (10 : ℝ) ^ 52 else 0) / 10 ^ 52 := by
  by_cases h : i = l
  · subst h; simp
  · have h' : (i : ℕ) ≠ (l : ℕ) := fun e => h (Fin.ext e)
    simp [h, h']

/-- Real form of `rowA`. -/
lemma rowA_real (i : Fin 45) : (rowA i : ℝ) = ∑ l : Fin 45,
    |(if (i : ℕ) = (l : ℕ) then (10 : ℝ) ^ 52 else 0) - ∑ k : Fin 45, (bN i k : ℝ) * (JN k l : ℝ)| := by
  unfold rowA
  simp only [lsum_range]
  simp only [Finset.sum_range]
  push_cast
  norm_num

lemma M0_eq (i l : Fin 45) : M0 i l
    = ((if (i : ℕ) = (l : ℕ) then (10 : ℝ) ^ 52 else 0) - ∑ k : Fin 45, (bN i k : ℝ) * (JN k l : ℝ))
      / 10 ^ 52 := by
  have e2 : ∑ k : Fin 45, Bq i k * qsl (env mR) (env mR) l (Pr k)
      = ∑ k : Fin 45, (bN i k : ℝ) * (JN k l : ℝ) / 10 ^ 52 :=
    Finset.sum_congr rfl fun k _ => by rw [sl_center, Bq]; ring
  rw [M0, e2, ind_eq, sub_div, Finset.sum_div]

/-- `∑ l |M0 i l|` through the integer certificate. -/
lemma M0_sum (i : Fin 45) : ∑ l, |M0 i l| = (rowA i : ℝ) / 10 ^ 52 := by
  rw [rowA_real, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  rw [M0_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 52)]

lemma Bq_dev_sum (i : Fin 45) :
    1 / 10 ^ 35 * ∑ k, |Bq i k| * (qds (Pr k) : ℝ) = 10 ^ 5 * (rowB i : ℝ) / 10 ^ 52 := by
  unfold rowB
  rw [lsum_range, Finset.sum_range]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Bq, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 12)]
  ring

lemma row_le (x y : Fin 45 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) (i : Fin 45) :
    ∑ l, |Mx x y i l| ≤ 1 / 10 ^ 10 := by
  have h1 : ∀ l, |Mx x y i l| ≤ |M0 i l| + 1 / 10 ^ 35 * ∑ k, |Bq i k| * (qdv l (Pr k) : ℝ) := by
    intro l
    have := Mx_dev x y hx hy i l
    calc |Mx x y i l| = |(Mx x y i l - M0 i l) + M0 i l| := by ring_nf
      _ ≤ |Mx x y i l - M0 i l| + |M0 i l| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h2 : ∑ l : Fin 45, (1 / 10 ^ 35 * ∑ k, |Bq i k| * (qdv l (Pr k) : ℝ))
      = 1 / 10 ^ 35 * ∑ k, |Bq i k| * (qds (Pr k) : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have e : ∀ k : Fin 45, ∑ l : Fin 45, |Bq i k| * (qdv l (Pr k) : ℝ) = |Bq i k| * (qds (Pr k) : ℝ) := by
      intro k
      rw [← Finset.mul_sum, ← qdv_sum 45 (Pr k) (Pr_ok k), Finset.sum_range]
    rw [Finset.sum_congr rfl fun k _ => e k]
  have h3 := rowAB_le i
  have h3' : ((rowA i : ℤ) : ℝ) + 10 ^ 5 * ((rowB i : ℤ) : ℝ) ≤ 10 ^ 42 := by exact_mod_cast h3
  calc ∑ l, |Mx x y i l|
      ≤ ∑ l, (|M0 i l| + 1 / 10 ^ 35 * ∑ k, |Bq i k| * (qdv l (Pr k) : ℝ)) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (rowA i : ℝ) / 10 ^ 52 + 10 ^ 5 * (rowB i : ℝ) / 10 ^ 52 := by
        rw [Finset.sum_add_distrib, h2, M0_sum, Bq_dev_sum]
    _ ≤ 1 / 10 ^ 10 := by
        rw [← add_div, div_le_iff₀ (by norm_num)]
        linarith

lemma abs_sub_le_dist (x y : Fin 45 → ℝ) (l : Fin 45) : |x l - y l| ≤ dist x y := by
  have := dist_le_pi_dist x y l
  rwa [Real.dist_eq] at this

lemma Phi_lip (x y : Fin 45 → ℝ) (hx : x ∈ Bx) (hy : y ∈ Bx) (i : Fin 45) :
    |Phi x i - Phi y i| ≤ 1 / 10 ^ 10 * dist x y := by
  rw [Phi_diff]
  have hd : 0 ≤ dist x y := dist_nonneg
  calc |∑ l, Mx x y i l * (x l - y l)|
      ≤ ∑ l, |Mx x y i l * (x l - y l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |Mx x y i l| * dist x y := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub_le_dist x y l) (abs_nonneg _)
    _ = (∑ l, |Mx x y i l|) * dist x y := by rw [Finset.sum_mul]
    _ ≤ 1 / 10 ^ 10 * dist x y := mul_le_mul_of_nonneg_right (row_le x y hx hy i) hd

/-- The system at the center through the integer data. -/
lemma sys_center (k : Fin 45) : sys mR k = (qevN mN (10 ^ 40) (Pr k) : ℝ) / 10 ^ 80 := by
  rw [sys, env_mR, qev_cast mN (10 ^ 40) (by norm_num) (Pr k)]
  generalize qevN mN (10 ^ 40) (Pr k) = v
  push_cast; ring

lemma center_res (i : Fin 45) : |Phi mR i - mR i| ≤ 1 / 10 ^ 40 := by
  have e : Phi mR i - mR i = -((resN i : ℝ) / 10 ^ 92) := by
    have hr : (resN i : ℝ) = ∑ k : Fin 45, (bN i k : ℝ) * (qevN mN (10 ^ 40) (Pr k) : ℝ) := by
      unfold resN
      rw [lsum_range, Finset.sum_range]
      simp only [Int.cast_sum, Int.cast_mul]
    have : ∀ k : Fin 45, Bq i k * sys mR k
        = (bN i k : ℝ) * (qevN mN (10 ^ 40) (Pr k) : ℝ) / 10 ^ 92 := by
      intro k; rw [sys_center, Bq]; ring
    rw [hr, Finset.sum_div]
    simp only [Phi, this]
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 92), div_le_iff₀ (by norm_num)]
  have h := resN_le i
  have h' : |((resN i : ℤ) : ℝ)| ≤ 10 ^ 52 := by exact_mod_cast h
  calc |(resN i : ℝ)| ≤ 10 ^ 52 := h'
    _ = 1 / 10 ^ 40 * 10 ^ 92 := by norm_num

lemma center_mem : mR ∈ Bx := by intro i; simp

lemma dist_center_le (x : Fin 45 → ℝ) (hx : x ∈ Bx) : dist x mR ≤ 1 / 10 ^ 35 := by
  rw [dist_pi_le_iff (by positivity)]
  intro i; rw [Real.dist_eq]; exact hx i

lemma Phi_mem (x : Fin 45 → ℝ) (hx : x ∈ Bx) : Phi x ∈ Bx := by
  intro i
  have h1 := Phi_lip x mR hx center_mem i
  have h2 := center_res i
  have h3 := dist_center_le x hx
  have h4 : 1 / 10 ^ 10 * dist x mR ≤ 1 / 10 ^ 10 * (1 / 10 ^ 35 : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : 1 / 10 ^ 10 * (1 / 10 ^ 35 : ℝ) + 1 / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
  calc |Phi x i - mR i|
      = |(Phi x i - Phi mR i) + (Phi mR i - mR i)| := by ring_nf
    _ ≤ |Phi x i - Phi mR i| + |Phi mR i - mR i| := abs_add_le _ _
    _ ≤ 1 / 10 ^ 35 := by linarith

lemma Bx_closed : IsClosed Bx := by
  have : Bx = ⋂ i : Fin 45, {x : Fin 45 → ℝ | |x i - mR i| ≤ 1 / 10 ^ 35} := by
    ext x; simp [Bx]
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const

instance : IsClosed Bx := Bx_closed

instance : Nonempty Bx := ⟨⟨_, center_mem⟩⟩

/-- `Phi` restricted to the box. -/
noncomputable def PhiB (x : Bx) : Bx := ⟨Phi x.1, Phi_mem x.1 x.2⟩

noncomputable def Kq : NNReal := ⟨1 / 10 ^ 10, by norm_num⟩

lemma PhiB_contr : ContractingWith Kq PhiB := by
  have hK : ((Kq : NNReal) : ℝ) < 1 := by show (1 / 10 ^ 10 : ℝ) < 1; norm_num
  refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  show dist (Phi x.1) (Phi y.1) ≤ (1 / 10 ^ 10 : ℝ) * dist x.1 y.1
  rw [dist_pi_le_iff (by have := dist_nonneg (x := x.1) (y := y.1); positivity)]
  intro i; rw [Real.dist_eq]; exact Phi_lip x.1 y.1 x.2 y.2 i

/-! ## Injectivity of `B` from `‖I - J0 B‖∞ ≤ 10⁻⁹` -/

/-- Real form of `rowC`. -/
lemma rowC_real (i : Fin 45) : (rowC i : ℝ) = ∑ l : Fin 45,
    |(if (i : ℕ) = (l : ℕ) then (10 : ℝ) ^ 52 else 0) - ∑ k : Fin 45, (JN i k : ℝ) * (bN k l : ℝ)| := by
  unfold rowC
  simp only [lsum_range]
  simp only [Finset.sum_range]
  push_cast
  norm_num

lemma JB_row (i : Fin 45) :
    ∑ l, |(if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l|
      ≤ 1 / 10 ^ 9 := by
  have e : ∑ l, |(if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l|
      = (rowC i : ℝ) / 10 ^ 52 := by
    rw [rowC_real, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    have e2 : ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l
        = ∑ k : Fin 45, (JN i k : ℝ) * (bN k l : ℝ) / 10 ^ 52 :=
      Finset.sum_congr rfl fun k _ => by rw [Bq]; ring
    rw [e2, ind_eq, ← Finset.sum_div, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 52)]
  rw [e, div_le_iff₀ (by norm_num)]
  have h : ((rowC i : ℤ) : ℝ) ≤ 10 ^ 43 := by exact_mod_cast rowC_le i
  calc (rowC i : ℝ) ≤ 10 ^ 43 := h
    _ = 1 / 10 ^ 9 * 10 ^ 52 := by norm_num

lemma Bq_inj (w : Fin 45 → ℝ) (h : ∀ i, ∑ k, Bq i k * w k = 0) : w = 0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |w i|) Finset.univ_nonempty
  have key : ∀ i, |w i| ≤ 1 / 10 ^ 9 * |w i0| := by
    intro i
    have e : w i = ∑ l, ((if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l := by
      have h0 : ∑ l, (∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l = 0 := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        have : ∀ k : Fin 45, ∑ l : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l * w l = 0 := by
          intro k
          simp only [mul_assoc]
          rw [← Finset.mul_sum, h k, mul_zero]
        rw [Finset.sum_congr rfl fun k _ => this k]
        simp
      have h1 : ∑ l : Fin 45, ((if i = l then (1 : ℝ) else 0)
            - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l
          = ∑ l : Fin 45, (if i = l then (1 : ℝ) else 0) * w l
            - ∑ l : Fin 45, (∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      rw [h1, h0, sub_zero]
      simp
    rw [e]
    calc |∑ l, ((if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l|
        ≤ ∑ l, |((if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l) * w l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |(if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l| * |w i0| :=
          Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hi0 l (Finset.mem_univ _)) (abs_nonneg _)
      _ = (∑ l, |(if i = l then (1 : ℝ) else 0) - ∑ k : Fin 45, (JN i k : ℝ) / 10 ^ 40 * Bq k l|) * |w i0| := by
          rw [Finset.sum_mul]
      _ ≤ 1 / 10 ^ 9 * |w i0| := mul_le_mul_of_nonneg_right (JB_row i) (abs_nonneg _)
  have h0 : |w i0| = 0 := by
    have := key i0
    have := abs_nonneg (w i0)
    nlinarith
  funext i
  have := key i
  rw [h0, mul_zero] at this
  exact abs_nonpos_iff.mp this

/-! ## Claim C0 for the term-list system -/

theorem C0sys : ∃! x : Fin 45 → ℝ, x ∈ Bx ∧ sys x = 0 := by
  set x0 := ContractingWith.fixedPoint PhiB PhiB_contr
  have hfix : PhiB x0 = x0 := ContractingWith.fixedPoint_isFixedPt PhiB_contr
  have hPhi : Phi x0.1 = x0.1 := congrArg Subtype.val hfix
  refine ⟨x0.1, ⟨x0.2, ?_⟩, ?_⟩
  · apply Bq_inj
    intro i
    have := congrFun hPhi i
    simp only [Phi] at this
    linarith
  · rintro y ⟨hy, hsy⟩
    have hPy : Phi y = y := by
      funext i; simp [Phi, hsy]
    have hd : dist y x0.1 ≤ 1 / 10 ^ 10 * dist y x0.1 := by
      rw [dist_pi_le_iff (by have := dist_nonneg (x := y) (y := x0.1); positivity)]
      intro i
      rw [Real.dist_eq]
      have := Phi_lip y x0.1 hy x0.2 i
      rwa [hPy, hPhi] at this
    have h0 : dist y x0.1 = 0 := by
      have := dist_nonneg (x := y) (y := x0.1)
      nlinarith
    exact dist_eq_zero.mp h0

end P12
