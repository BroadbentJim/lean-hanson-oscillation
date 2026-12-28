import Main.Exponent
open Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]
  {p : Ty E}

theorem Ray.power (h : Ray p) {α : ℝ} (ha : 0 < α)
    (he : ∀ n : ℕ, 0 < n → count p n = (n:ℝ)^α) (a b : ℝ) (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) :
    op (d a p) (d b p) = d (radius α⁻¹ a b) p := by
  have hn (n : ℕ) : copies p n = d ((n:ℝ)^α) p := by
    rcases Nat.eq_zero_or_pos n with e|e
    · subst n;rw [Nat.cast_zero,Real.zero_rpow ha.ne',dz];rfl
    rw [h.copies_eq,he _ e]
  have rat (i j k : ℕ) :
      op (d (((i:ℝ)/k)^α) p) (d (((j:ℝ)/k)^α) p) = d ((((i:ℝ)+j)/k)^α) p := by
    have e := congrArg (d (((k:ℝ)^α)⁻¹)) (copies_add (p := p) i j).symm
    rw [dop,hn,hn,hn,dd,dd,dd,Nat.cast_add] at e
    rw [Real.div_rpow (by positivity) (by positivity),Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity)]
    simpa only [div_eq_mul_inv,mul_comm] using e
  let x := a ^ α⁻¹
  let y := b ^ α⁻¹
  let i (k : ℕ) := ⌊x * (k:ℝ)⌋₊
  let j (k : ℕ) := ⌊y * (k:ℝ)⌋₊
  have tx : Tendsto (fun k => (i k:ℝ)/k) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop (Real.rpow_nonneg h₁ _)).comp tendsto_natCast_atTop_atTop
  have ty : Tendsto (fun k => (j k:ℝ)/k) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop (Real.rpow_nonneg h₂ _)).comp tendsto_natCast_atTop_atTop
  have tm : Continuous fun t : ℝ => d t p := d_joint.comp (continuous_id.prodMk continuous_const)
  have tt := (tm.tendsto _).comp ((tx.add ty).rpow_const (Or.inr ha.le))
  have ta := tx.rpow_const (p := α) (Or.inr ha.le)
  have tb := ty.rpow_const (p := α) (Or.inr ha.le)
  have la := (tm.tendsto _).comp ta
  have lb := (tm.tendsto _).comp tb
  have ax : x^α = a := Real.rpow_inv_rpow h₁ ha.ne'
  have by' : y^α = b := Real.rpow_inv_rpow h₂ ha.ne'
  rw [ax] at la
  rw [by'] at lb
  have heq : Tendsto (fun k => op (d (((i k:ℝ)/k)^α) p) (d (((j k:ℝ)/k)^α) p))
      atTop (𝓝 (op (d a p) (d b p))) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro z
    apply tendsto_of_tendsto_of_dist (((ev z).tendsto _).comp (((right (d a p)).tendsto _).comp lb))
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun k => op_dist (dlip a (((i k:ℝ)/k)^α) p) (d (((j k:ℝ)/k)^α) p) z) ?_
    have tt' := ((tendsto_const_nhds (x := a)).dist ta).mul_const (mass p)
    rwa [ax,dist_self,zero_mul] at tt'
  rw [radius,inv_inv]
  exact tendsto_nhds_unique heq (tt.congr' (Eventually.of_forall fun k => by
    simp only [Function.comp_apply,← add_div,rat]))

omit [SeparableSpace E] [Fact (NormStable (X := E))] in
theorem round_norm {K : Type*} [RCLike K] [NormedSpace K E] [IsScalarTower ℝ K E]
    (h : Round K p) (a : K) : d a p = d ‖a‖ p := by
  by_cases e : a = 0
  · simp [e]
  let u := a / (‖a‖ : K)
  have hu : ‖u‖ = 1 := by
    unfold u; rw [norm_div,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr e)]
  have hr : d (‖a‖ : K) p = d ‖a‖ p := by
    refine exteq (d (‖a‖ : K)) (d ‖a‖) (dc _) (dc _) ?_ p
    intro v
    rw [dp,dp,RCLike.real_smul_eq_coe_smul (K := K)]
  rw [← hr,← h u hu,dd,dd,show (‖a‖ : K)*u = a from mul_div_cancel₀ _
    (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e))]
  rw [← dd,h u hu]

end Hanson.KM
