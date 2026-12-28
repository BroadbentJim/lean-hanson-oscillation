import Main.Algebra
open Set Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Sym (p : Ty E) := d (-1 : ℝ) p = p

theorem commuteD {K : Type*} [RCLike K] [NormedSpace K E] [IsScalarTower ℝ K E]
    (a : ℝ) (b : K) (q : Ty E) : d a (d b q) = d b (d a q) := by
  refine exteq (fun p => d a (d b p)) (fun p => d b (d a p)) ((dc _).comp (dc _))
    ((dc _).comp (dc _)) ?_ q
  intro u
  rw [dp,dp,dp,dp,RCLike.real_smul_eq_coe_smul (K := K),
    RCLike.real_smul_eq_coe_smul (K := K),smul_comm]

theorem Sym.scale {p : Ty E} (h : Sym p) (b : ℝ) : Sym (d b p) := by
  unfold Sym
  rw [dd,mul_comm,← dd,h]

theorem small {p : Ty E} (h : Sym p) {a : ℝ} (ha : |a| ≤ 1) (x : E) :
    (d a p).val x ≤ p.val x := by
  have aux (q : Ty E) : (d a q).val x ≤ max (q.val x) ((d (-1 : ℝ) q).val x) := by
    refine extend (P := fun q => (d a q).val x ≤ max (q.val x) ((d (-1 : ℝ) q).val x))
      (isClosed_le ((ev x).comp (dc _)) ((ev x).max ((ev x).comp (dc _)))) ?_ q
    intro u
    rw [dp,dp]
    change ‖x + a • u‖ ≤ max ‖x + u‖ ‖x + (-1 : ℝ) • u‖
    rw [neg_one_smul]
    let b := (1+a)/2
    let c := (1-a)/2
    have hb : 0 ≤ b := by unfold b; linarith [(abs_le.mp ha).1]
    have hc : 0 ≤ c := by unfold c; linarith [(abs_le.mp ha).2]
    have he : x+a • u = b • (x+u) + c • (x + -u) := by unfold b c; module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hb,Real.norm_of_nonneg hc]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ ‖x + -u‖) hb)
      (mul_le_mul_of_nonneg_left (le_max_right ‖x+u‖ _) hc)) ?_
    rw [← add_mul,show b+c=1 by unfold b c;ring,one_mul]
  simpa only [show d (-1 : ℝ) p = p from h,max_self] using aux p

theorem monoD {p : Ty E} (h : Sym p) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (x : E) :
    (d a p).val x ≤ (d b p).val x := by
  rcases eq_or_lt_of_le (ha.trans hb) with e|e
  · rw [le_antisymm hb (e.ge.trans ha)]
  have ht := small (h.scale b) (a := a/b) (by
    rw [abs_of_nonneg (div_nonneg ha e.le),div_le_iff₀ e,one_mul]; exact hb) x
  rwa [dd,div_mul_cancel₀ _ e.ne'] at ht

theorem sym_zero : Sym (pt (0 : E)) := by simp [Sym]

variable [SeparableSpace E] [Fact (NormStable (X := E))]
theorem Sym.add {p q : Ty E} (h : Sym p) (k : Sym q) : Sym (op p q) := by
  unfold Sym at *
  rw [dop,h,k]

theorem below {p : Ty E} (h : Sym p) (q : Ty E) (x : E) :
    q.val x ≤ (op p q).val x := by
  have h' := op_le (p := pt (0:E)) (q := p) (fun y => by
    simpa only [dz] using small h (a := 0) (by norm_num) y) q x
  rwa [zero_op] at h'

theorem first_sym {K : Type*} [RCLike K] [NormedSpace K E]
    (hi : ¬ FiniteDimensional K E) : ∃ p : Ty E, Sym p ∧ 0 < mass p := by
  let C (x : E) := {p : Ty E | 1/2 ≤ p.val x}
  have aux (s : Finset E) : ({p : Ty E | mass p ≤ 1} ∩ ⋂ x ∈ s, C x).Nonempty := by
    let Y := Submodule.span K (s : Set E)
    have : FiniteDimensional K Y := FiniteDimensional.span_of_finite K s.finite_toSet
    have ne : ∃ z, z ∉ Y := by
      by_contra! h
      exact hi (Module.Finite.of_surjective Y.subtype (fun z => ⟨⟨z,h z⟩,rfl⟩))
    obtain ⟨u,_,hu,h⟩ := riesz_lemma_of_lt_one Y.isClosed_of_finiteDimensional ne
      (by norm_num : (1:ℝ)/2 < 1)
    refine ⟨pt u,by change mass (pt u) ≤ 1; rw [mp,hu],mem_iInter₂.mpr ?_⟩
    intro x hx
    change 1/2 ≤ ‖x+u‖
    simpa only [sub_neg_eq_add,add_comm] using h (-x) (Y.neg_mem (Submodule.subset_span hx))
  obtain ⟨p,_,hp⟩ := (compact_mass 1).inter_iInter_nonempty C
    (fun x => isClosed_le continuous_const (ev x)) aux
  refine ⟨op (d (-1:ℝ) p) p,?_,?_⟩
  · unfold Sym
    rw [dop,dd,neg_mul_neg,one_mul,d_one,comm]
  · have hb (r : Ty E) : 1/2 ≤ mass (op r p) := by
      refine extend (P := fun s => 1/2 ≤ mass (op s p))
        (isClosed_le continuous_const (mc.comp (left _))) ?_ r
      intro u
      rw [mass,opt]
      exact mem_iInter.mp hp _
    exact lt_of_lt_of_le (by norm_num) (hb _)
end Hanson.KM
