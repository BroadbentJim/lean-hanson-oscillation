import Hanson.Uniform

open Set Topology Filter TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Hanson

def budget (ε : ℝ) (n : ℕ) := ε/4 * (1 - 1 / ((n : ℝ)+1))

theorem budget_lt {ε : ℝ} (he : 0 < ε) (n : ℕ) : budget ε n < ε/4 := by
  unfold budget
  apply mul_lt_of_lt_one_right (by positivity)
  exact sub_lt_self _ (by positivity)

theorem budget_inc {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    budget ε n < budget ε (n+1) := by
  unfold budget
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

namespace Data
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : Data 𝕜 (SeqLp 𝕜 p))

/-- The invariant controls the entire finite span in the radius-two ball.
The last scalar still records the mass to be added later. -/
structure Stage (q : F.K) (ε : ℝ) (n : ℕ) where
  gens : Set (SeqLp 𝕜 p)
  finite : gens.Finite
  cut : ℕ
  support : ∀ x ∈ Submodule.span 𝕜 gens, Before cut x
  control : ∀ x ∈ Submodule.span 𝕜 gens, ∀ b : ℝ, 0 ≤ b →
    ‖x‖ ^ p.toReal + b ^ p.toReal ≤ (2 : ℝ) ^ p.toReal →
    dist (q.val.val (x,(b : 𝕜))) (q.val.val (0,(radius p.toReal ‖x‖ b : 𝕜))) ≤ budget ε n

def initial (hp : p ≠ ⊤) (q : F.K) (ε : ℝ) : F.Stage q ε 0 where
  gens := ∅
  finite := finite_empty
  cut := 0
  support := by
    intro x hx
    simp only [Submodule.span_empty, Submodule.mem_bot] at hx
    subst x
    exact fun _ _ => rfl
  control := by
    intro x hx b hb _
    simp only [Submodule.span_empty, Submodule.mem_bot] at hx
    subst x
    rw [norm_zero, radius_left (positive_exp hp) hb, dist_self]
    simp [budget]

variable [SeparableSpace (SeqLp 𝕜 p)]

theorem grow (hp : p ≠ ⊤) (q : F.K) (hq : F.FixedAt q)
    {ε : ℝ} (he : 0 < ε) (n : ℕ) (S : F.Stage q ε n) :
    ∃ u : SeqLp 𝕜 p, ∃ T : F.Stage q ε (n+1), S.cut < T.cut ∧
      ‖u‖ = 1 ∧ After S.cut u ∧ Before T.cut u ∧ S.gens ⊆ T.gens ∧ u ∈ T.gens := by
  let Y := Submodule.span 𝕜 S.gens
  let : FiniteDimensional 𝕜 Y := FiniteDimensional.span_of_finite 𝕜 S.finite
  obtain ⟨u,hu,hs⟩ := F.select_block hp q hq S.cut Y (sub_pos.mpr (budget_inc he n))
  obtain ⟨eu,au,k,hk,bu⟩ := hu
  have hr := positive_exp hp
  have hb : ∀ y ∈ Submodule.span 𝕜 (insert u S.gens), Before k y := by
    intro y hy
    obtain ⟨a,x,hx,rfl⟩ := Submodule.mem_span_insert.mp hy
    intro i hi
    change a • u i + x i = 0
    rw [bu i hi, S.support x hx i (hk.le.trans hi), smul_zero, add_zero]
  refine ⟨u, ⟨insert u S.gens, S.finite.insert u, k, hb, ?_⟩,
    hk, eu, au, bu, subset_insert _ _, mem_insert _ _⟩
  intro y hy b hb0' hmass
  obtain ⟨a,x,hx,rfl⟩ := Submodule.mem_span_insert.mp hy
  rw [add_comm (a • u) x] at hmass ⊢
  have hadd : ‖x + a • u‖ ^ p.toReal = ‖x‖ ^ p.toReal + ‖a‖ ^ p.toReal := by
    have hsep : ∀ i, x i = 0 ∨ (a • u) i = 0 := by
      intro i
      rcases le_or_gt S.cut i with hi | hi
      · exact Or.inl (S.support x hx i hi)
      · right
        change a • u i = 0
        rw [au i hi, smul_zero]
    rw [disjoint_sum hp hsep, norm_smul, eu, mul_one]
  rw [hadd] at hmass
  have hx0 := Real.rpow_nonneg (norm_nonneg x) p.toReal
  have ha0 := Real.rpow_nonneg (norm_nonneg a) p.toReal
  have hb0 := Real.rpow_nonneg hb0' p.toReal
  have hx2 : ‖x‖ ≤ 2 :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hr).mp (by linarith)
  have ha2 : ‖a‖ ≤ 2 :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hr).mp (by linarith)
  have hb2 : b ≤ 2 :=
    (Real.rpow_le_rpow_iff hb0' (by norm_num) hr).mp (by linarith)
  let r := radius p.toReal ‖a‖ b
  have hr0 : 0 ≤ r := radius_nonneg (norm_nonneg _) hb0'
  have hrp : r ^ p.toReal = ‖a‖ ^ p.toReal + b ^ p.toReal :=
    radius_pow hr (norm_nonneg _) hb0'
  have hrad : radius p.toReal ‖x + a • u‖ b = radius p.toReal ‖x‖ r := by
    change (‖x + a • u‖ ^ p.toReal + b ^ p.toReal) ^ p.toReal⁻¹ =
      (‖x‖ ^ p.toReal + r ^ p.toReal) ^ p.toReal⁻¹
    rw [hadd, hrp, add_assoc]
  have hold := S.control x hx r hr0 (by rw [hrp, ← add_assoc]; exact hmass)
  have hnew := hs x hx a (b : 𝕜) hx2 ha2 (by rw [RCLike.norm_ofReal, abs_of_nonneg hb0']; exact hb2)
  rw [RCLike.norm_ofReal, abs_of_nonneg hb0'] at hnew
  rw [hrad]
  exact (dist_triangle _ (q.val.val (x,(r : 𝕜))) _).trans
    ((add_le_add hnew hold).trans (by linarith))

end Data
end Hanson
