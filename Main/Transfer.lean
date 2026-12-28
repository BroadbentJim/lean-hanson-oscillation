import Main.Radial
open scoped ENNReal
noncomputable section
namespace Hanson
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def sphereOsc (g : Ball X → Value) (Z : Submodule 𝕜 X) :=
  sSup {d : ℝ | ∃ x y : Ball X, x.val ∈ Z ∧ y.val ∈ Z ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
    d = |(g x).val - (g y).val|}

def OscStable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (g : Ball X → Value) : Prop :=
  ∀ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 Y →
    ∀ ε : ℝ, 0 < ε → ∃ Z : Submodule 𝕜 X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧
      ¬ FiniteDimensional 𝕜 Z ∧ sphereOsc g Z < ε

def ContainsLp (Y : Submodule 𝕜 X) : Prop :=
  ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ ⊤ ∧
    ∃ J : SeqLp 𝕜 p →L[𝕜] X, (∀ x, J x ∈ Y) ∧ ∀ x, ‖x‖ ≤ ‖J x‖

theorem BddSeq.mapL {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {x : ℕ → E} (h : BddSeq x) (J : E →L[𝕜] X) : BddSeq (J ∘ x) := by
  obtain ⟨R,hR⟩ := h
  exact ⟨‖J‖*R,fun i => (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR i) (norm_nonneg _))⟩

variable [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

theorem transfer (g : Ball X → Value) (hc : UniformContinuous g)
    (hd : DoubleLimit (g ∘ retract))
    (hemb : ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → ¬ FiniteDimensional 𝕜 Y → ContainsLp Y) :
    OscStable 𝕜 g := by
  intro Y hY hinf ε he
  obtain ⟨p,hp,hfin,J,hJ,hlo⟩ := hemb Y hY hinf
  let f := g ∘ retract ∘ J
  have hdl : DoubleLimit f := by
    intro x y hx hy
    simpa only [f, Function.comp_apply, map_add] using
      hd (J ∘ x) (J ∘ y) (hx.mapL J) (hy.mapL J)
  obtain ⟨u,hu,δ,_,hlt,h⟩ := theorem12_proved 𝕜 p hfin f
    (hc.comp (retract_uc.comp J.uniformContinuous)) hdl ε he
  let W := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  let L := J.comp W.subtypeL
  let Z := L.toLinearMap.range
  have ha : AntilipschitzWith 1 L := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact hlo (x-y : W)
  have hW : IsClosed (W : Set (SeqLp 𝕜 p)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W := hW.completeSpace_coe
  refine ⟨Z,?_,ha.isClosed_range L.uniformContinuous,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hJ x
  · intro hf
    exact hu.infinite_span (Module.Finite.of_injective L.toLinearMap.rangeRestrict
      (fun x y e => ha.injective (congrArg Subtype.val e)))
  have liftS (z : Ball X) (hz : z.val ∈ Z) (hz1 : ‖z.val‖ = 1) :
      ∃ w, InBlockSphere u w ∧ retract (J w) = z := by
    obtain ⟨x,hx⟩ := hz
    change J x.val = z.val at hx
    have hx0 : x.val ≠ 0 := by
      intro e
      rw [← hx,e,map_zero,norm_zero] at hz1
      norm_num at hz1
    have hxpos := norm_pos_iff.mpr hx0
    have hxle := hlo x.val
    rw [hx,hz1] at hxle
    let a := ‖x.val‖⁻¹
    have ha1 : 1 ≤ a := one_le_inv₀ hxpos |>.mpr hxle
    have hap : 0 < a := zero_lt_one.trans_le ha1
    refine ⟨(a : 𝕜) • x.val,⟨W.smul_mem _ x.property,?_⟩,?_⟩
    · rw [norm_smul,RCLike.norm_ofReal,abs_of_pos hap]
      exact inv_mul_cancel₀ hxpos.ne'
    rw [map_smul,hx, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    apply Subtype.ext
    have hr : rad (a • z.val) = a := by
      rw [rad, norm_smul, Real.norm_eq_abs, abs_of_pos hap, hz1, mul_one,max_eq_right ha1]
    exact show (rad (a • z.val))⁻¹ • a • z.val = z.val by rw [hr,inv_smul_smul₀ hap.ne']
  have hu0 : u 0 ∈ W := Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self 0))
  let z := retract (J (u 0))
  have hzm : z.val ∈ Z := by
    change (rad (J (u 0)))⁻¹ • J (u 0) ∈ Z
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact Z.smul_mem _ ⟨⟨u 0,hu0⟩,rfl⟩
  have hz1 : ‖z.val‖ = 1 := by
    have hg := hlo (u 0)
    rw [hu.1] at hg
    change ‖(rad (J (u 0)))⁻¹ • J (u 0)‖ = 1
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (rad_pos _)),rad,max_eq_right hg,
      inv_mul_cancel₀ (zero_lt_one.trans_le hg).ne']
  refine lt_of_le_of_lt (csSup_le ⟨_,z,z,hzm,hzm,hz1,hz1,rfl⟩ ?_) hlt
  rintro d ⟨v,w,hv,hw,hv1,hw1,rfl⟩
  obtain ⟨x,hx,rfl⟩ := liftS v hv hv1
  obtain ⟨y,hy,rfl⟩ := liftS w hw hw1
  rw [← Real.dist_eq]
  exact h x y hx hy

end Hanson
