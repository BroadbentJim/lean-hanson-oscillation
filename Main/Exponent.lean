import Main.Dilation
open Set Topology TopologicalSpace
noncomputable section
namespace Hanson.KM

theorem compare_pow {a b : ℝ} (_ha : 0 < a) (hb : 0 < b)
    (h : ∀ n : ℕ, a^n ≤ 2*b^n) : a ≤ b := by
  by_contra! hn
  obtain ⟨n,e⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div hb).mpr hn)
  rw [div_pow,lt_div_iff₀ (by positivity)] at e
  exact e.not_ge (h n)

theorem exponent (f : ℕ → ℝ) (h1 : f 1 = 1) (h2 : f 2 ≤ 2)
    (hm : Monotone f) (hp : ∀ i j, f (i*j) = f i*f j) :
    ∃ α ∈ Icc (0:ℝ) 1, ∀ n : ℕ, 0 < n → f n = (n:ℝ)^α := by
  have hmin : 1 ≤ f 2 := h1.ge.trans (hm (by decide))
  obtain ⟨α,hα,hα'⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (show ContinuousOn (fun t : ℝ => (2:ℝ)^t) (Icc 0 1) from
      (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).continuousOn)
    (show f 2 ∈ Icc ((2:ℝ)^(0:ℝ)) ((2:ℝ)^(1:ℝ)) by simpa using And.intro hmin h2)
  change (2:ℝ)^α = f 2 at hα'
  have powf (n k : ℕ) : f (n^k) = (f n)^k := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ,hp,ih,pow_succ]
  refine ⟨α,hα,?_⟩
  intro n hn
  have fp := zero_lt_one.trans_le (h1.ge.trans (hm (show 1 ≤ n from hn)))
  have np : 0 < (n:ℝ)^α := Real.rpow_pos_of_pos (by positivity) _
  have bounds (k : ℕ) : (f n)^k ≤ 2*((n:ℝ)^α)^k ∧ ((n:ℝ)^α)^k ≤ 2*(f n)^k := by
    obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ n^k from Nat.one_le_pow k n hn)
      (by decide : (1:ℕ) < 2)
    have fl := hm lo
    have fh := hm hi.le
    rw [powf,powf] at fl fh
    have aux (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : (x^j)^α = (x^α)^j := by
      rw [← Real.rpow_natCast_mul hx, mul_comm,Real.rpow_mul_natCast hx]
    have nl := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^m)
      (show (2:ℝ)^m ≤ (n:ℝ)^k by exact_mod_cast lo) hα.1
    have nh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)^k)
      (show (n:ℝ)^k ≤ (2:ℝ)^(m+1) by exact_mod_cast hi.le) hα.1
    rw [aux _ (by positivity),aux _ (by positivity),hα'] at nl nh
    rw [pow_succ'] at fh nh
    have h := mul_le_mul_of_nonneg_right h2 (pow_nonneg (zero_le_one.trans hmin) m)
    constructor <;> linarith
  exact le_antisymm (compare_pow fp np (fun k => (bounds k).1))
    (compare_pow np fp (fun k => (bounds k).2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]

structure Ray (p : Ty E) : Prop where
  sym : Sym p
  unit : mass p = 1
  law : ∀ a : ℝ, mix a p = d (mass (mix a p)) p

def copies (p : Ty E) := fold (fun _ => p)
def count (p : Ty E) (n : ℕ) := mass (copies p n)
variable {p : Ty E} (h : Ray p)

omit [NormedSpace ℝ E] in
theorem copies_succ (n : ℕ) : copies p (n+1) = op (copies p n) p := rfl
theorem copies_add (i j : ℕ) : copies p (i+j) = op (copies p i) (copies p j) := by
  induction j with
  | zero => exact (op_zero _).symm
  | succ j ih => rw [← Nat.add_assoc,copies_succ,ih,assoc,copies_succ]

include h
theorem Ray.scalar (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    op (d a p) (d b p) = d (mass (op (d a p) (d b p))) p := by
  rcases ha.eq_or_lt with e|e
  · subst a
    rw [dz,zero_op,dm,h.unit,mul_one,Real.norm_of_nonneg hb]
  have he : op (d a p) (d b p) = d a (mix (b/a) p) := by
    rw [mix,dop,dd,mul_div_cancel₀ _ e.ne']
  have hn : 0 ≤ mass (mix (b/a) p) := nn _ _
  rw [he,h.law,dd,dm,h.unit,mul_one,Real.norm_of_nonneg (mul_nonneg e.le hn)]

theorem Ray.copies_eq (n : ℕ) : copies p n = d (count p n) p := by
  induction n with
  | zero =>
    have e : count p 0 = 0 := (mp (0:E)).trans norm_zero
    rw [e,dz];rfl
  | succ n ih =>
    unfold count
    rw [copies_succ,ih]
    simpa only [d_one] using h.scalar (count p n) 1 (nn _ _) zero_le_one

theorem Ray.alpha : ∃ α ∈ Icc (0:ℝ) 1, ∀ n : ℕ, 0 < n → count p n = (n:ℝ)^α := by
  have he : copies p 1 = p := zero_op _
  refine exponent (count p) (by unfold count;rw [he,h.unit]) ?_ ?_ ?_
  · change mass (op (copies p 1) p) ≤ 2
    rw [he]
    exact (mass_add _ _).trans (by rw [h.unit];norm_num)
  · apply monotone_nat_of_le_succ
    intro n
    unfold count
    rw [copies_succ,comm]
    exact below h.sym _ 0
  · intro i j
    have aux (k : ℕ) : copies p (i*k) = d (count p i) (copies p k) := by
      induction k with
      | zero => exact (show d (count p i) (pt (0:E)) = pt 0 by simp).symm
      | succ k ih => rw [Nat.mul_succ,copies_add,ih,copies_succ,dop,← h.copies_eq]
    have hn : 0 ≤ count p i := nn _ _
    change mass (copies p (i*j)) = _
    rw [aux,dm,Real.norm_of_nonneg hn];rfl
end Hanson.KM
