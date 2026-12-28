import Hanson.Tails

open Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Hanson

theorem uniform_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : ℕ → X → Value} {g : X → Value} (he : UniformEquicontinuous f)
    (hp : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x, dist (f i x) (g x) ≤ ε := by
  have h := (he.equicontinuous.tendsto_uniformFun_iff_pi atTop g).mpr
    (tendsto_pi_nhds.mpr hp)
  filter_upwards [Metric.tendsto_nhds.mp h _ hε] with i hi
  exact (UniformFun.dist_le hε.le).mp hi.le

namespace Data
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [SeparableSpace (SeqLp 𝕜 p)] (F : Data 𝕜 (SeqLp 𝕜 p))

def FixedAt (q : F.K) : Prop :=
  ∀ a : Coeff 𝕜 p.toReal, F.μ a.val.1 a.val.2 q.val q.val = q.val.val

theorem one_step (hp : p ≠ ⊤) (q : F.K) (hq : F.FixedAt q)
    (u : ℕ → Ball (SeqLp 𝕜 p)) (hu : Tendsto (fun i => F.pt (u i)) atTop (𝓝 q.val))
    (x : SeqLp 𝕜 p) (a b : 𝕜) :
    Tendsto (fun i => q.val.val (x + a • (u i).val,b)) atTop
      (𝓝 (q.val.val (x,(radius p.toReal ‖a‖ ‖b‖ : 𝕜)))) := by
  let r := radius p.toReal ‖a‖ ‖b‖
  have hr : 0 ≤ r := radius_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow : r ^ p.toReal = ‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal :=
    radius_pow (positive_exp hp) (norm_nonneg _) (norm_nonneg _)
  by_cases hz : r = 0
  · rw [hz, Real.zero_rpow (positive_exp hp).ne'] at hpow
    have ha := Real.rpow_nonneg (norm_nonneg a) p.toReal
    have hb := Real.rpow_nonneg (norm_nonneg b) p.toReal
    have za : a = 0 := norm_eq_zero.mp
      ((Real.rpow_eq_zero (norm_nonneg _) (positive_exp hp).ne').mp
        (by linarith))
    have zb : b = 0 := norm_eq_zero.mp
      ((Real.rpow_eq_zero (norm_nonneg _) (positive_exp hp).ne').mp
        (by linarith))
    change Tendsto _ _ (𝓝 (q.val.val (x,(r : 𝕜))))
    rw [hz]
    simp only [za, zb, zero_smul, add_zero, RCLike.ofReal_zero]
    exact tendsto_const_nhds
  have hne : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hz
  have hc : ‖a / (r : 𝕜)‖ ^ p.toReal + ‖b / (r : 𝕜)‖ ^ p.toReal = 1 := by
    rw [norm_div, norm_div, RCLike.norm_ofReal, abs_of_nonneg hr,
        Real.div_rpow (norm_nonneg _) hr, Real.div_rpow (norm_nonneg _) hr,
        ← add_div, ← hpow, div_self (Real.rpow_pos_of_pos (lt_of_le_of_ne hr (Ne.symm hz)) _).ne']
  let c : Coeff 𝕜 p.toReal := ⟨(a / (r : 𝕜),b / (r : 𝕜)), hc⟩
  have h := F.left_limit c.val.1 c.val.2 q.val q.val u hu (x,(r : 𝕜))
  rw [hq c] at h
  have hmul (t : 𝕜) : (r : 𝕜) * (t / (r : 𝕜)) = t := by field_simp
  simpa only [c, hmul] using h

/-- Choose one vector that works for all old partial sums and both scalars
simultaneously. The compact domain includes the unit sphere in its interior. -/
theorem select_block (hp : p ≠ ⊤) (q : F.K) (hq : F.FixedAt q)
    (m : ℕ) (Y : Submodule 𝕜 (SeqLp 𝕜 p)) [FiniteDimensional 𝕜 Y]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : SeqLp 𝕜 p, Tail m u ∧
      ∀ x ∈ Y, ∀ a b : 𝕜, ‖x‖ ≤ 2 → ‖a‖ ≤ 2 → ‖b‖ ≤ 2 →
        dist (q.val.val (x + a • u,b))
          (q.val.val (x,(radius p.toReal ‖a‖ ‖b‖ : 𝕜))) ≤ ε := by
  obtain ⟨u,ht,hu⟩ := F.escape q
  let : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let : ProperSpace Y := FiniteDimensional.proper_rclike 𝕜 Y
  let Z := Metric.closedBall (0 : Y × 𝕜 × 𝕜) 2
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (i : ℕ) (z : Z) :=
    q.val.val (z.val.1.val + z.val.2.1 • (u i).val, z.val.2.2)
  let g (z : Z) :=
    q.val.val (z.val.1.val,(radius p.toReal ‖z.val.2.1‖ ‖z.val.2.2‖ : 𝕜))
  have hh : UniformEquicontinuous f := by
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    obtain ⟨δ,hδ,h⟩ := F.modulus (η/2) (by positivity)
    refine ⟨δ/3,by positivity,?_⟩
    intro x y hxy i
    apply lt_of_le_of_lt _ (half_lt_self hη)
    apply h q.val
    refine le_trans (add_le_add (displacement (u i) x.val.1.val y.val.1.val
      x.val.2.1 y.val.2.1) (le_refl (dist x.val.2.2 y.val.2.2))) ?_
    change dist x.val y.val < δ/3 at hxy
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hxy
    change dist x.val.1 y.val.1 + dist x.val.2.1 y.val.2.1 + dist x.val.2.2 y.val.2.2 ≤ δ
    linarith [hxy.1,hxy.2.1,hxy.2.2]
  have hpw (z : Z) : Tendsto (fun i => f i z) atTop (𝓝 (g z)) :=
    F.one_step hp q hq u hu _ _ _
  obtain ⟨i,hi,hmi⟩ := ((uniform_bound hh hpw hε).and (eventually_ge_atTop m)).exists
  refine ⟨(u i).val, tail_weaken hmi (ht i), ?_⟩
  intro x hx a b hx' ha hb
  have hz : ((⟨x,hx⟩ : Y),a,b) ∈ Z := by
    rw [show Z = Metric.closedBall (0 : Y × 𝕜 × 𝕜) 2 from rfl, Metric.mem_closedBall,
      dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le hx' (max_le ha hb)
  exact hi ⟨_,hz⟩

end Data
end Hanson
