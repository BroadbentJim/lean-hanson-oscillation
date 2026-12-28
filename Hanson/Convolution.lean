import Hanson.Profile

open Filter Topology TopologicalSpace Set
noncomputable section
namespace Hanson

/-- A function whose values are recovered along every approximating
sequence from a dense parametrisation is continuous. -/
theorem approx_continuous {X U : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (pt : U → X) (g : U → Value) (f : X → Value)
    (hr : ∀ q, ∃ u : ℕ → U, Tendsto (fun i => pt (u i)) atTop (𝓝 q))
    (h : ∀ q (u : ℕ → U), Tendsto (fun i => pt (u i)) atTop (𝓝 q) →
      Tendsto (fun i => g (u i)) atTop (𝓝 (f q))) : Continuous f := by
  let : MetricSpace X := metrizableSpaceMetric X
  apply SeqContinuous.continuous
  intro x q hx
  have pick (i : ℕ) : ∃ v, dist (x i) (pt v) < 1 / ((i : ℝ) + 1) ∧
      dist (g v) (f (x i)) < 1 / ((i : ℝ) + 1) := by
    obtain ⟨u,hu⟩ := hr (x i)
    have hp : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp hu _ hp).and
      (Metric.tendsto_nhds.mp (h _ u hu) _ hp)).exists
    exact ⟨u j, (dist_comm _ _).trans_lt hj, hj'⟩
  choose u hu hv using pick
  have hs := near_limit (v := fun i => pt (u i)) hx hu
  exact near_limit (h q u hs) hv

namespace Data
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeparableSpace E] (F : Data 𝕜 E)

omit [SeparableSpace E] in
theorem sum_limit (a b : 𝕜) (q r : F.P) (u v : ℕ → Ball E)
    (hu : Tendsto (fun i => F.pt (u i)) atTop (𝓝 q))
    (hv : Tendsto (fun j => F.pt (v j)) atTop (𝓝 r)) (z : E × 𝕜) :
    ∃ l : Value,
      Tendsto (fun i => r.val (z.1 + (z.2*a) • (u i).val, z.2*b)) atTop (𝓝 l) ∧
      Tendsto (fun j => q.val (z.1 + (z.2*b) • (v j).val, z.2*a)) atTop (𝓝 l) := by
  let X (i : ℕ) := z.1 + (z.2*a) • (u i).val
  let Y (j : ℕ) := (z.2*b) • (v j).val
  have hX : BddSeq X := by
    refine ⟨‖z.1‖ + ‖z.2*a‖, fun i => (norm_add_le _ _).trans ?_⟩
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) (u i).property)
  have hY : BddSeq Y := by
    refine ⟨‖z.2*b‖, fun j => ?_⟩
    dsimp [Y]
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (v j).property
  refine matrix_limit (F.dl X Y hX hY)
    (fun i => F.rep_eval hv (X i) (z.2*b)) ?_
  intro j
  have h := F.rep_eval hu (z.1 + Y j) (z.2*a)
  exact h.congr' (Eventually.of_forall fun i => congrArg F.f (add_right_comm _ _ _))

def μ (a b : 𝕜) (q r : F.P) : Profile 𝕜 E := fun z =>
  (F.sum_limit a b q r (F.rep q) (F.rep r) (F.rep_lim q) (F.rep_lim r) z).choose

theorem left_limit (a b : 𝕜) (q r : F.P) (u : ℕ → Ball E)
    (hu : Tendsto (fun i => F.pt (u i)) atTop (𝓝 q)) (z : E × 𝕜) :
    Tendsto (fun i => r.val (z.1 + (z.2*a) • (u i).val, z.2*b)) atTop
      (𝓝 (F.μ a b q r z)) := by
  obtain ⟨l,hl,hl'⟩ := F.sum_limit a b q r u (F.rep r) hu (F.rep_lim r) z
  have eq : l = F.μ a b q r z := tendsto_nhds_unique hl'
    (F.sum_limit a b q r (F.rep q) (F.rep r) (F.rep_lim q) (F.rep_lim r) z).choose_spec.2
  rw [← eq]
  exact hl

theorem right_limit (a b : 𝕜) (q r : F.P) (v : ℕ → Ball E)
    (hv : Tendsto (fun j => F.pt (v j)) atTop (𝓝 r)) (z : E × 𝕜) :
    Tendsto (fun j => q.val (z.1 + (z.2*b) • (v j).val, z.2*a)) atTop
      (𝓝 (F.μ a b q r z)) := by
  obtain ⟨l,hl,hl'⟩ := F.sum_limit a b q r (F.rep q) v (F.rep_lim q) hv z
  have eq : l = F.μ a b q r z := tendsto_nhds_unique hl (F.left_limit a b q r _ (F.rep_lim q) z)
  rw [← eq]
  exact hl'

theorem μ_left (a b : 𝕜) (r : F.P) : Continuous fun q => F.μ a b q r := by
  apply continuous_pi
  intro z
  exact approx_continuous F.pt (fun u => r.val (z.1 + (z.2*a) • u.val,z.2*b))
    _ F.has_rep (fun q u hu => F.left_limit a b q r u hu z)

theorem μ_right (a b : 𝕜) (q : F.P) : Continuous (F.μ a b q) := by
  apply continuous_pi
  intro z
  exact approx_continuous F.pt (fun v => q.val (z.1 + (z.2*b) • v.val,z.2*a))
    _ F.has_rep (fun r v hv => F.right_limit a b q r v hv z)

theorem μ_pt_left (a b : 𝕜) (u : Ball E) (r : F.P) (z : E × 𝕜) :
    F.μ a b (F.pt u) r z = r.val (z.1 + (z.2*a) • u.val, z.2*b) :=
  tendsto_nhds_unique (F.left_limit a b (F.pt u) r (fun _ => u) tendsto_const_nhds z)
    tendsto_const_nhds

theorem μ_pt (a b : 𝕜) (u v : Ball E) :
    F.μ a b (F.pt u) (F.pt v) = F.raw (a • u.val + b • v.val) := by
  funext z
  rw [F.μ_pt_left]
  simp only [pt, prof, raw, smul_add, smul_smul, add_assoc]

omit [SeparableSpace E] in
/-- Two, three, or four successive uses of this helper extend an identity
while all its arguments are still independent. -/
theorem ext_pt {Z : Type*} [TopologicalSpace Z] [T2Space Z] (f g : F.P → Z)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f (F.pt u) = g (F.pt u)) (q : F.P) : f q = g q :=
  F.extendP (p := fun r => f r = g r) (isClosed_eq hf hg) h q

theorem μ_coeff (q r : F.P) (z : E × 𝕜) :
    Continuous fun c : 𝕜 × 𝕜 => F.μ c.1 c.2 q r z := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff_le]
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff_le.mp F.uc ε he
  let k := ‖z.2‖ + 1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨δ / (2*k), by positivity, ?_⟩
  intro a b hab
  let pred (x y : F.P) := dist (F.μ a.1 a.2 x y z) (F.μ b.1 b.2 x y z) ≤ ε
  refine F.extendP (p := fun x => pred x r)
    (isClosed_le (((continuous_apply z).comp (F.μ_left _ _ r)).dist
      ((continuous_apply z).comp (F.μ_left _ _ r))) continuous_const) ?_ q
  intro u
  refine F.extendP (p := pred (F.pt u))
    (isClosed_le (((continuous_apply z).comp (F.μ_right _ _ _)).dist
      ((continuous_apply z).comp (F.μ_right _ _ _))) continuous_const) ?_ r
  intro v
  dsimp [pred]
  rw [F.μ_pt, F.μ_pt]
  dsimp only [raw]
  apply h
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, add_sub_add_comm,
    ← sub_smul, ← sub_smul]
  have h1 : ‖a.1 - b.1‖ ≤ dist a b := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖a.2 - b.2‖ ≤ dist a b := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hd := (le_div_iff₀ (by positivity : 0 < 2*k)).mp hab
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) ?_
  rw [norm_smul, norm_smul]
  have hu := (mul_le_of_le_one_right (norm_nonneg (a.1-b.1)) u.property).trans h1
  have hv := (mul_le_of_le_one_right (norm_nonneg (a.2-b.2)) v.property).trans h2
  apply le_trans (mul_le_mul (show ‖z.2‖ ≤ k by unfold k; linarith) (add_le_add hu hv)
    (by positivity) hk.le)
  nlinarith

theorem μ_small (z : E × 𝕜) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : 𝕜), 2 * ‖z.2 * a‖ ≤ δ → ∀ u v w : F.P,
    dist (F.μ a b u w z) (F.μ a b v w z) < ε := by
  obtain ⟨δ,hδ,h⟩ := F.modulus (ε / 2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro a b ha u v w
  have hc := (continuous_apply z).comp (F.μ_left a b w)
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine F.extendP (p := fun x => dist (F.μ a b x w z) (F.μ a b v w z) ≤ ε/2)
    (isClosed_le (hc.dist continuous_const) continuous_const) ?_ u
  intro i
  refine F.extendP (p := fun y => dist (F.μ a b (F.pt i) w z) (F.μ a b y w z) ≤ ε/2)
    (isClosed_le (continuous_const.dist hc) continuous_const) ?_ v
  intro j
  rw [F.μ_pt_left, F.μ_pt_left]
  apply h
  rw [dist_self, add_zero, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul]
  have hij : ‖i.val - j.val‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [i.property,j.property])
  exact (mul_le_mul_of_nonneg_left hij (norm_nonneg _)).trans ((mul_comm _ _).trans_le ha)

end Data
end Hanson
