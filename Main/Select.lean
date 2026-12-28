import Main.NoMax
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace K E] [IsScalarTower ℝ K E] [SeparableSpace E] [Fact (NormStable (X := E))]

structure Power (K : Type*) [RCLike K] [NormedSpace K E] (p : Ty E) (r : ℝ) : Prop where
  hr : 1 ≤ r
  sym : Sym p
  unit : mass p = 1
  eq : ∀ (a : K) (b : ℝ), 0 ≤ b →
    op (d a p) (d b p) = d (radius r ‖a‖ b) p

theorem power_exists (hi : ¬ FiniteDimensional K E) : ∃ (p : Ty E) (r : ℝ), Power K p r := by
  obtain ⟨C,hC,hc⟩ := minimal (round_cone K hi)
  obtain ⟨p,hp,hu,hl⟩ := eigen hc
  have ray : Ray p := ⟨hc.1.sym hp,hu,hl⟩
  obtain ⟨α,hα,he⟩ := ray.alpha
  have ha : 0 < α := by
    rcases hα.1.eq_or_lt with e|e
    · exfalso
      apply noIdem ray
      have h2 := ray.copies_eq 2
      rw [he 2 (by decide),← e,Real.rpow_zero,d_one] at h2
      exact (show op p p = copies p 2 by
        change op p p = op (op (pt 0) p) p
        rw [zero_op]).trans h2
    exact e
  refine ⟨p,α⁻¹,(one_le_inv₀ ha).mpr hα.2,ray.sym,hu,?_⟩
  intro a b hb
  rw [round_norm (hC hp).2 a]
  exact ray.power ha he _ _ (norm_nonneg _) hb

variable {p : Ty E} {r : ℝ}
omit [IsScalarTower ℝ K E] in
theorem select (h : Power K p r) (Y : Submodule K E) [FiniteDimensional K Y]
    {ε : ℝ} (he : 0 < ε) : ∃ u : E, ∀ x ∈ Y, ∀ a : K, ∀ b : ℝ,
      ‖x‖ ≤ 2 → ‖a‖ ≤ 1 → 0 ≤ b → b ≤ 1 →
      dist ((d b p).val (x+a • u)) ((d (radius r ‖a‖ b) p).val x) ≤ ε := by
  obtain ⟨u,hu⟩ := rep p
  obtain ⟨R,hR⟩ := bdd hu
  have hr := (norm_nonneg _).trans (hR 0)
  have : ProperSpace K := FiniteDimensional.proper_rclike K K
  have : ProperSpace Y := FiniteDimensional.proper_rclike K Y
  let Z := Metric.closedBall (0 : Y × K × ℝ) 2
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (i : ℕ) (z : Z) :=
    (d z.val.2.2 p).val (z.val.1.val + z.val.2.1 • u i)
  let g (z : Z) := (op (d z.val.2.1 p) (d z.val.2.2 p)).val z.val.1.val
  have hit (z : Z) : Tendsto (fun i => f i z) atTop (𝓝 (g z)) := by
    have ht := (((ev z.val.1.val).comp (left (d z.val.2.2 p))).tendsto _).comp
      (((dc z.val.2.1).tendsto _).comp hu)
    simpa only [Function.comp_def,dp,opt,f,g] using ht
  have eqc : UniformEquicontinuous f := by
    rw [Metric.uniformEquicontinuous_iff]
    intro η hη
    let t := η/(R+2)
    have ht : 0 < t := by unfold t; positivity
    refine ⟨t,ht,?_⟩
    intro x y hxy i
    change dist x.val y.val < t at hxy
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hxy
    let X := x.val.1.val + x.val.2.1 • u i
    let W := y.val.1.val + y.val.2.1 • u i
    have hd : dist X W ≤ dist x.val.1 y.val.1 + dist x.val.2.1 y.val.2.1 * R := by
      unfold X W
      rw [dist_eq_norm,add_sub_add_comm,← sub_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,dist_eq_norm,dist_eq_norm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR i) (norm_nonneg _))
    refine lt_of_le_of_lt (dist_triangle _ ((d x.val.2.2 p).val W) _) ?_
    refine lt_of_le_of_lt (add_le_add ((lip _ X W).trans hd)
      (dlip x.val.2.2 y.val.2.2 p W)) ?_
    rw [h.unit,mul_one]
    have hv : t*(R+2) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith [hxy.1,hxy.2.2,mul_le_mul_of_nonneg_right hxy.2.1.le hr]
  have hy := (eqc.equicontinuous.tendsto_uniformFun_iff_pi atTop g).mpr (tendsto_pi_nhds.mpr hit)
  have ht : TendstoUniformly f g atTop := UniformFun.tendsto_iff_tendstoUniformly.mp hy
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformly_iff.mp ht ε he).exists
  refine ⟨u i,?_⟩
  intro x hx a b hx2 ha hb hb'
  have hz : ((⟨x,hx⟩ : Y),a,b) ∈ Z := by
    change _ ∈ Metric.closedBall _ _
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact max_le hx2 (max_le (ha.trans (by norm_num))
      (by rw [Real.norm_of_nonneg hb];linarith))
  rw [← h.eq _ _ hb,dist_comm]
  exact (hi ⟨_,hz⟩).le
end Hanson.KM
