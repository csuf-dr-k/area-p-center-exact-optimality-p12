/-!
# Sparse polynomials of degree ≤ 2: exact slope identity and deviation bounds

New for p = 12.  The p = 9/11 root parts (`C_root.lean`) are hard-wired to 5/6 unknowns; with
45 unknowns the slope identity, the Jacobian deviation bound and the rational evaluations are proved
once, generically, for lists of terms `QT`.

* `qev_sub`: `p(x) - p(y) = ∑ m < n, qsl x y m p * (x m - y m)` (exact slope identity).
* `qsl_dev`: `|qsl x y m p - qsl z z m p| ≤ δ * qdv m p` when `x`, `y` are within `δ` of `z`.
* `qdv_sum`: `∑ m < n, qdv m p = qds p`.
* `qsl_cast`, `qev_cast`: rational evaluation at `z = zN / D` through integer arithmetic.
-/

namespace P12

/-- Terms of an integer polynomial of degree ≤ 2 in variables indexed by `ℕ`:
constant `c`, linear `c * x i`, quadratic `c * x i * x j`. -/
inductive QT : Type
  | k : ℤ → QT
  | l : ℤ → ℕ → QT
  | q : ℤ → ℕ → ℕ → QT
  deriving Inhabited

namespace QT

/-- Real value of a term. -/
noncomputable def ev (x : ℕ → ℝ) : QT → ℝ
  | k c => (c : ℝ)
  | l c i => (c : ℝ) * x i
  | q c i j => (c : ℝ) * x i * x j

/-- Slope coefficient of variable `m` between the points `x` and `y`. -/
noncomputable def sl (x y : ℕ → ℝ) (m : ℕ) : QT → ℝ
  | k _ => 0
  | l c i => if i = m then (c : ℝ) else 0
  | q c i j => (if i = m then (c : ℝ) * x j else 0) + (if j = m then (c : ℝ) * y i else 0)

/-- All variable indices are below `n`. -/
def ok (n : ℕ) : QT → Bool
  | k _ => true
  | l _ i => decide (i < n)
  | q _ i j => decide (i < n) && decide (j < n)

/-- Deviation weight of the slope coefficient of variable `m`. -/
def dv (m : ℕ) : QT → ℤ
  | k _ => 0
  | l _ _ => 0
  | q c i j => |c| * ((if i = m then 1 else 0) + (if j = m then 1 else 0))

/-- Total deviation weight. -/
def ds : QT → ℤ
  | k _ => 0
  | l _ _ => 0
  | q c _ _ => 2 * |c|

/-- Integer slope coefficient at the rational point `zN / D`, scaled by `D`. -/
def slN (zN : ℕ → ℤ) (D : ℤ) (m : ℕ) : QT → ℤ
  | k _ => 0
  | l c i => if i = m then c * D else 0
  | q c i j => (if i = m then c * zN j else 0) + (if j = m then c * zN i else 0)

/-- Integer value at the rational point `zN / D`, scaled by `D²`. -/
def evN (zN : ℕ → ℤ) (D : ℤ) : QT → ℤ
  | k c => c * D * D
  | l c i => c * zN i * D
  | q c i j => c * zN i * zN j

lemma ev_sub (x y : ℕ → ℝ) (n : ℕ) (t : QT) (ht : t.ok n = true) :
    t.ev x - t.ev y = ∑ m ∈ Finset.range n, t.sl x y m * (x m - y m) := by
  cases t with
  | k c => simp [ev, sl]
  | l c i =>
    simp only [ok, decide_eq_true_eq] at ht
    simp only [ev, sl, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ht)]
    ring
  | q c i j =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [ev, sl, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ht.1),
      ite_eq_left (Finset.mem_range.2 ht.2)]
    ring

lemma abs_cmul_sub_le (c a b δ : ℝ) (h : |a - b| ≤ δ) : |c * a - c * b| ≤ |c| * δ := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

lemma sl_dev (x y z : ℕ → ℝ) (δ : ℝ) (hx : ∀ j, |x j - z j| ≤ δ) (hy : ∀ j, |y j - z j| ≤ δ)
    (m : ℕ) (t : QT) : |t.sl x y m - t.sl z z m| ≤ δ * (t.dv m : ℝ) := by
  cases t with
  | k c => simp [sl, dv]
  | l c i =>
    simp only [sl, dv, Int.cast_zero, mul_zero]
    split_ifs <;> simp
  | q c i j =>
    have h1 := abs_cmul_sub_le (c : ℝ) (x j) (z j) δ (hx j)
    have h2 := abs_cmul_sub_le (c : ℝ) (y i) (z i) δ (hy i)
    simp only [sl, dv]
    push_cast
    by_cases hi : i = m <;> by_cases hj : j = m
    · simp only [ite_eq_left hi, ite_eq_left hj]
      have e : (c : ℝ) * x j + (c : ℝ) * y i - ((c : ℝ) * z j + (c : ℝ) * z i)
          = ((c : ℝ) * x j - (c : ℝ) * z j) + ((c : ℝ) * y i - (c : ℝ) * z i) := by ring
      rw [e]
      calc |((c : ℝ) * x j - (c : ℝ) * z j) + ((c : ℝ) * y i - (c : ℝ) * z i)|
          ≤ |(c : ℝ) * x j - (c : ℝ) * z j| + |(c : ℝ) * y i - (c : ℝ) * z i| := abs_add_le _ _
        _ ≤ |(c : ℝ)| * δ + |(c : ℝ)| * δ := add_le_add h1 h2
        _ = δ * (|(c : ℝ)| * (1 + 1)) := by ring
    · simp only [ite_eq_left hi, ite_eq_right hj, add_zero]
      calc |(c : ℝ) * x j - (c : ℝ) * z j| ≤ |(c : ℝ)| * δ := h1
        _ = δ * (|(c : ℝ)| * 1) := by ring
    · simp only [ite_eq_right hi, ite_eq_left hj, zero_add]
      calc |(c : ℝ) * y i - (c : ℝ) * z i| ≤ |(c : ℝ)| * δ := h2
        _ = δ * (|(c : ℝ)| * 1) := by ring
    · simp [ite_eq_right hi, ite_eq_right hj]

lemma dv_sum (n : ℕ) (t : QT) (ht : t.ok n = true) :
    ∑ m ∈ Finset.range n, (t.dv m : ℝ) = (t.ds : ℝ) := by
  cases t with
  | k c => simp [dv, ds]
  | l c i => simp [dv, ds]
  | q c i j =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [dv, ds]
    push_cast
    simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 ht.1),
      ite_eq_left (Finset.mem_range.2 ht.2)]
    ring

lemma sl_cast (zN : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0) (m : ℕ) (t : QT) :
    t.sl (fun n => (zN n : ℝ) / D) (fun n => (zN n : ℝ) / D) m = (t.slN zN D m : ℝ) / D := by
  cases t with
  | k c => simp [sl, slN]
  | l c i =>
    simp only [sl, slN]
    split_ifs
    · push_cast; field_simp
    · simp
  | q c i j =>
    simp only [sl, slN]
    split_ifs <;> push_cast <;> field_simp <;> ring

lemma ev_cast (zN : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0) (t : QT) :
    t.ev (fun n => (zN n : ℝ) / D) = (t.evN zN D : ℝ) / D ^ 2 := by
  cases t with
  | k c => simp only [ev, evN]; push_cast; field_simp
  | l c i => simp only [ev, evN]; push_cast; field_simp
  | q c i j => simp only [ev, evN]; push_cast; field_simp

end QT

/-- Real value of a term list. -/
noncomputable def qev (x : ℕ → ℝ) (p : List QT) : ℝ := (p.map (QT.ev x)).sum

/-- Slope coefficient of variable `m` of a term list. -/
noncomputable def qsl (x y : ℕ → ℝ) (m : ℕ) (p : List QT) : ℝ := (p.map (QT.sl x y m)).sum

/-- Deviation weight of variable `m` of a term list. -/
def qdv (m : ℕ) (p : List QT) : ℤ := (p.map (QT.dv m)).sum

/-- Total deviation weight of a term list. -/
def qds (p : List QT) : ℤ := (p.map QT.ds).sum

/-- All indices of a term list are below `n`. -/
def qok (n : ℕ) (p : List QT) : Bool := p.all (QT.ok n)

/-- Integer slope coefficient of a term list at `zN / D`, scaled by `D`. -/
def qslN (zN : ℕ → ℤ) (D : ℤ) (m : ℕ) (p : List QT) : ℤ := (p.map (QT.slN zN D m)).sum

/-- Integer value of a term list at `zN / D`, scaled by `D²`. -/
def qevN (zN : ℕ → ℤ) (D : ℤ) (p : List QT) : ℤ := (p.map (QT.evN zN D)).sum

lemma qev_sub (x y : ℕ → ℝ) (n : ℕ) (p : List QT) (hp : qok n p = true) :
    qev x p - qev y p = ∑ m ∈ Finset.range n, qsl x y m p * (x m - y m) := by
  induction p with
  | nil => simp [qev, qsl]
  | cons a p ih =>
    simp only [qok, List.all_cons, Bool.and_eq_true] at hp
    have h1 := QT.ev_sub x y n a hp.1
    have h2 := ih hp.2
    simp only [qev, qsl, List.map_cons, List.sum_cons] at h2 ⊢
    rw [show a.ev x + (p.map (QT.ev x)).sum - (a.ev y + (p.map (QT.ev y)).sum)
        = (a.ev x - a.ev y) + ((p.map (QT.ev x)).sum - (p.map (QT.ev y)).sum) by ring, h1, h2,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring

lemma qsl_dev (x y z : ℕ → ℝ) (δ : ℝ) (hx : ∀ j, |x j - z j| ≤ δ) (hy : ∀ j, |y j - z j| ≤ δ)
    (m : ℕ) (p : List QT) : |qsl x y m p - qsl z z m p| ≤ δ * (qdv m p : ℝ) := by
  induction p with
  | nil => simp [qsl, qdv]
  | cons a p ih =>
    simp only [qsl, qdv, List.map_cons, List.sum_cons] at ih ⊢
    push_cast
    have h1 := QT.sl_dev x y z δ hx hy m a
    rw [show a.sl x y m + (p.map (QT.sl x y m)).sum - (a.sl z z m + (p.map (QT.sl z z m)).sum)
        = (a.sl x y m - a.sl z z m) + ((p.map (QT.sl x y m)).sum - (p.map (QT.sl z z m)).sum) by ring]
    calc _ ≤ |a.sl x y m - a.sl z z m| + |(p.map (QT.sl x y m)).sum - (p.map (QT.sl z z m)).sum| :=
          abs_add_le _ _
      _ ≤ δ * (a.dv m : ℝ) + δ * (((p.map (QT.dv m)).sum : ℤ) : ℝ) := add_le_add h1 ih
      _ = _ := by push_cast; ring

lemma qdv_sum (n : ℕ) (p : List QT) (hp : qok n p = true) :
    ∑ m ∈ Finset.range n, (qdv m p : ℝ) = (qds p : ℝ) := by
  induction p with
  | nil => simp [qdv, qds]
  | cons a p ih =>
    simp only [qok, List.all_cons, Bool.and_eq_true] at hp
    simp only [qdv, qds, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    rw [Finset.sum_add_distrib, QT.dv_sum n a hp.1, ih hp.2]

lemma qsl_cast (zN : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0) (m : ℕ) (p : List QT) :
    qsl (fun n => (zN n : ℝ) / D) (fun n => (zN n : ℝ) / D) m p = (qslN zN D m p : ℝ) / D := by
  induction p with
  | nil => simp [qsl, qslN]
  | cons a p ih =>
    simp only [qsl, qslN, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    rw [QT.sl_cast zN D hD m a, ih, add_div]

lemma qev_cast (zN : ℕ → ℤ) (D : ℤ) (hD : (D : ℝ) ≠ 0) (p : List QT) :
    qev (fun n => (zN n : ℝ) / D) p = (qevN zN D p : ℝ) / D ^ 2 := by
  induction p with
  | nil => simp [qev, qevN]
  | cons a p ih =>
    simp only [qev, qevN, List.map_cons, List.sum_cons] at ih ⊢
    push_cast at ih ⊢
    rw [QT.ev_cast zN D hD a, ih, add_div]

/-- A list sum over `List.range n` is the corresponding `Finset.range` sum. -/
lemma lsum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

end P12
