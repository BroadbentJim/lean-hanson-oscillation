import Hanson.Statement

open Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Hanson

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℝ}

def radius (r s t : ℝ) : ℝ := (s ^ r + t ^ r) ^ r⁻¹

theorem radius_pow (hr : 0 < r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    radius r s t ^ r = s ^ r + t ^ r :=
  Real.rpow_inv_rpow (by positivity) hr.ne'

theorem radius_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ radius r s t := by unfold radius; positivity

theorem pow_inj (hr : 0 < r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ r = y ^ r) : x = y := by
  have k := congrArg (fun t : ℝ => t ^ r⁻¹) h
  change (x ^ r) ^ r⁻¹ = (y ^ r) ^ r⁻¹ at k
  rwa [Real.rpow_rpow_inv hx hr.ne', Real.rpow_rpow_inv hy hr.ne'] at k

theorem radius_right (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) : radius r s 0 = s := by
  rw [radius, Real.zero_rpow hr.ne', add_zero, Real.rpow_rpow_inv hs hr.ne']

theorem radius_left (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) : radius r 0 s = s := by
  rw [radius, Real.zero_rpow hr.ne', zero_add, Real.rpow_rpow_inv hs hr.ne']

abbrev Coeff (𝕜 : Type*) [RCLike 𝕜] (r : ℝ) :=
  {c : 𝕜 × 𝕜 // ‖c.1‖ ^ r + ‖c.2‖ ^ r = 1}

theorem coeff_le (hr : 0 < r) (a : Coeff 𝕜 r) :
    ‖a.val.1‖ ≤ 1 ∧ ‖a.val.2‖ ≤ 1 := by
  have h := a.property
  constructor
  · apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hr).mp
    rw [Real.one_rpow]
    linarith [Real.rpow_nonneg (norm_nonneg a.val.2) r]
  · apply (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hr).mp
    rw [Real.one_rpow]
    linarith [Real.rpow_nonneg (norm_nonneg a.val.1) r]

def cwt (r : ℝ) (n : ℕ) := (1 / ((n : ℝ)+1)) ^ r⁻¹
def dwt (r : ℝ) (n : ℕ) := ((n : ℝ) / ((n : ℝ)+1)) ^ r⁻¹

def weight (𝕜 : Type*) [RCLike 𝕜] (hr : 0 < r) (n : ℕ) : Coeff 𝕜 r :=
  ⟨((cwt r n : 𝕜), (dwt r n : 𝕜)), by
    dsimp only [cwt, dwt]
    rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), Real.rpow_inv_rpow (by positivity) hr.ne',
      Real.rpow_inv_rpow (by positivity) hr.ne', ← add_div, add_comm (1 : ℝ),
      div_self (by positivity)]⟩

theorem weight_zero (hr : 0 < r) : (weight 𝕜 hr 0).val = (1,0) := by
  simp [weight, cwt, dwt, Real.zero_rpow (inv_ne_zero hr.ne')]

theorem weight_succ (hr : 0 < r) (n : ℕ) :
    (weight 𝕜 hr (n+1)).val.1 = (weight 𝕜 hr (n+1)).val.2 * (weight 𝕜 hr n).val.1 := by
  dsimp only [weight, cwt, dwt]
  rw [← RCLike.ofReal_mul, ← Real.mul_rpow (by positivity) (by positivity)]
  have h : ((↑(n+1) : ℝ) / (↑(n+1) + 1)) * (1 / ((n : ℝ)+1)) =
      1 / (↑(n+1) + 1 : ℝ) := by
    push_cast
    field_simp
  rw [h]

theorem weight_lim (hr : 0 < r) : Tendsto (cwt r) atTop (𝓝 0) := by
  have h := (Real.continuous_rpow_const (by positivity : 0 ≤ r⁻¹)).continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  unfold cwt
  simpa only [Function.comp_def, Real.zero_rpow (inv_ne_zero hr.ne')] using h

section Sequence
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem positive_exp (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne' hp

theorem separable_lp (𝕜 : Type*) [RCLike 𝕜] (hp : p ≠ ⊤) :
    SeparableSpace (SeqLp 𝕜 p) := by
  let L (s : Finset ℕ) (x : ℕ → 𝕜) : SeqLp 𝕜 p := ∑ i ∈ s, lp.single (E := fun _ : ℕ => 𝕜) p i (x i)
  have hc (s : Finset ℕ) : Continuous (L s) := by
    unfold L
    apply continuous_finsetSum
    intro i _
    simpa only [Function.comp_def, lp.singleContinuousLinearMap_apply] using
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.comp
        (continuous_apply (A := fun _ : ℕ => 𝕜) i)
  have h := IsSeparable.iUnion (fun s => isSeparable_range (hc s))
  apply isSeparable_univ_iff.mp
  apply h.closure.mono
  intro x _
  have ht : Tendsto (fun s : Finset ℕ => L s x) atTop (𝓝 x) :=
    lp.hasSum_single hp x
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun s =>
    subset_closure (mem_iUnion.mpr ⟨s, (fun i => x i), rfl⟩))

theorem disjoint_sum (hp : p ≠ ⊤) {x y : SeqLp 𝕜 p} (h : ∀ i, x i = 0 ∨ y i = 0) :
    ‖x + y‖ ^ p.toReal = ‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal := by
  have hr := positive_exp hp
  apply (lp.hasSum_norm hr (x+y)).unique
  apply ((lp.hasSum_norm hr x).add (lp.hasSum_norm hr y)).congr_fun
  intro i
  change ‖x i + y i‖ ^ p.toReal = ‖x i‖ ^ p.toReal + ‖y i‖ ^ p.toReal
  rcases h i with hx | hy
  · simp [hx, Real.zero_rpow hr.ne']
  · simp [hy, Real.zero_rpow hr.ne']

def Before (m : ℕ) (x : SeqLp 𝕜 p) := ∀ i, m ≤ i → x i = 0
def After (m : ℕ) (x : SeqLp 𝕜 p) := ∀ i, i < m → x i = 0
def Tail (m : ℕ) (x : SeqLp 𝕜 p) :=
  ‖x‖ = 1 ∧ After m x ∧ ∃ k > m, Before k x

omit [Fact (1 ≤ p)] in
theorem tail_weaken {m n : ℕ} (hle : m ≤ n) {x : SeqLp 𝕜 p} (h : Tail n x) : Tail m x := by
  obtain ⟨e,a,k,hk,b⟩ := h
  exact ⟨e, fun i hi => a i (lt_of_lt_of_le hi hle), k, lt_of_le_of_lt hle hk, b⟩

theorem tail_unit (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    ∃ x : SeqLp 𝕜 p, Tail m x := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  refine ⟨lp.single (E := fun _ : ℕ => 𝕜) p m 1, ?_, ?_, m+1, by omega, ?_⟩
  · rw [lp.norm_single hp, norm_one]
  · exact fun i hi => lp.single_apply_ne (E := fun _ : ℕ => 𝕜) p m 1 hi.ne
  · exact fun i hi => lp.single_apply_ne (E := fun _ : ℕ => 𝕜) p m 1 (j := i) (by omega)

theorem tail_sum (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) {m k : ℕ}
    {x y : SeqLp 𝕜 p} (hx : Tail m x) (hb : Before k x) (hm : m ≤ k) (hy : Tail k y) :
    Tail m (a.val.1 • x + a.val.2 • y) := by
  obtain ⟨ex,ax,_⟩ := hx
  obtain ⟨ey,ay,j,hj,by'⟩ := hy
  refine ⟨?_, ?_, j, lt_of_le_of_lt hm hj, ?_⟩
  · apply pow_inj (positive_exp hp) (norm_nonneg _) zero_le_one
    rw [disjoint_sum hp, norm_smul, norm_smul, ex, ey, mul_one, mul_one, Real.one_rpow]
    · exact a.property
    · intro i
      change a.val.1 • x i = 0 ∨ a.val.2 • y i = 0
      rcases le_or_gt k i with h | h
      · exact Or.inl (by rw [hb i h, smul_zero])
      · exact Or.inr (by rw [ay i h, smul_zero])
  · intro i hi
    change a.val.1 • x i + a.val.2 • y i = 0
    rw [ax i hi, ay i (lt_of_lt_of_le hi hm), smul_zero, smul_zero, add_zero]
  · intro i hi
    change a.val.1 • x i + a.val.2 • y i = 0
    rw [hb i (le_trans hj.le hi), by' i hi, smul_zero, smul_zero, add_zero]

end Sequence
end Hanson
