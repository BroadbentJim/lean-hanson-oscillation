import Hanson.Convolution

open Filter Set Topology TopologicalSpace
noncomputable section
namespace Hanson.Data

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeparableSpace E] (F : Data 𝕜 E)

theorem μ_pt_right (a b : 𝕜) (q : F.P) (v : Ball E) (z : E × 𝕜) :
    F.μ a b q (F.pt v) z = q.val (z.1 + (z.2*b) • v.val,z.2*a) :=
  tendsto_nhds_unique (F.right_limit a b q (F.pt v) (fun _ => v) tendsto_const_nhds z)
    tendsto_const_nhds

theorem μ_scale (a b : 𝕜) (q r : F.P) (x : E) (t : 𝕜) :
    F.μ (a/2) (b/2) q r (x,t) = F.μ a b q r (x,t/2) := by
  refine F.ext_pt (fun s => F.μ (a/2) (b/2) s r (x,t)) (fun s => F.μ a b s r (x,t/2))
    ((continuous_apply _).comp (F.μ_left _ _ _)) ((continuous_apply _).comp (F.μ_left _ _ _)) ?_ q
  intro u
  rw [F.μ_pt_left, F.μ_pt_left]
  dsimp only
  rw [show t * (a/2) = t/2*a by ring, show t * (b/2) = t/2*b by ring]

theorem μ_cancel (a b : 𝕜) (q r : F.P) (x : E) (t : 𝕜) :
    F.μ (a/2) (b/2) q r (x,2*t) = F.μ a b q r (x,t) := by
  rw [F.μ_scale, show 2*t/2 = t by ring]

theorem μ_shiftL (a b : 𝕜) (q q' r : F.P)
    (h : ∀ x t, q'.val (x,t) = q.val (x,t/2)) :
    F.μ a b q' r = F.μ (a/2) b q r := by
  refine F.ext_pt (F.μ a b q') (F.μ (a/2) b q) (F.μ_right _ _ _) (F.μ_right _ _ _) ?_ r
  intro v
  funext z
  rw [F.μ_pt_right, F.μ_pt_right, h, mul_div_assoc]

theorem μ_shiftR (a b : 𝕜) (q r r' : F.P)
    (h : ∀ x t, r'.val (x,t) = r.val (x,t/2)) :
    F.μ a b q r' = F.μ a (b/2) q r := by
  refine F.ext_pt (fun s => F.μ a b s r') (fun s => F.μ a (b/2) s r)
    (F.μ_left _ _ _) (F.μ_left _ _ _) ?_ q
  intro u
  funext z
  rw [F.μ_pt_left, F.μ_pt_left, h, mul_div_assoc]

/-- The coefficients are halved only on the ambient profile space.
This keeps every realised combination in the unit ball. -/
def halfVec (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (u v : Ball E) : Ball E :=
  ⟨(a/2) • u.val + (b/2) • v.val, by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    apply le_trans (add_le_add (mul_le_of_le_one_right (norm_nonneg _) u.property)
      (mul_le_of_le_one_right (norm_nonneg _) v.property))
    rw [norm_div, norm_div, RCLike.norm_two]
    linarith [h.1,h.2]⟩

def H (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (q r : F.P) : F.P :=
  ⟨F.μ (a/2) (b/2) q r, by
    refine F.extendP (p := fun s => F.μ (a/2) (b/2) s r ∈ closure (range F.prof))
      (isClosed_closure.preimage (F.μ_left _ _ _)) ?_ q
    intro u
    refine F.extendP (p := fun s => F.μ (a/2) (b/2) (F.pt u) s ∈ closure (range F.prof))
      (isClosed_closure.preimage (F.μ_right _ _ _)) ?_ r
    intro v
    rw [F.μ_pt]
    exact subset_closure ⟨halfVec a b h u v,rfl⟩⟩

theorem H_pt (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (u v : Ball E) :
    F.H a b h (F.pt u) (F.pt v) = F.pt (halfVec a b h u v) :=
  Subtype.ext (F.μ_pt _ _ _ _)

theorem H_left (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (r : F.P) :
    Continuous fun q => F.H a b h q r :=
  (F.μ_left (a/2) (b/2) r).subtype_mk _

theorem H_right (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (q : F.P) :
    Continuous (F.H a b h q) :=
  (F.μ_right (a/2) (b/2) q).subtype_mk _

theorem H_scale (a b : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1) (q r y : F.P)
    (hy : y.val = F.μ a b q r) (x : E) (t : 𝕜) :
    (F.H a b h q r).val (x,t) = y.val (x,t/2) := by
  rw [hy]
  exact F.μ_scale _ _ _ _ _ _

theorem interchange (a b c d : 𝕜) (h : ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1)
    (k : ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1) (x y z w : F.P) :
    F.μ a b (F.H c d k x y) (F.H c d k z w) =
    F.μ c d (F.H a b h x z) (F.H a b h y w) := by
  refine F.ext_pt
    (fun x => F.μ a b (F.H c d k x y) (F.H c d k z w))
    (fun x => F.μ c d (F.H a b h x z) (F.H a b h y w))
    ((F.μ_left _ _ _).comp (F.H_left _ _ _ _)) ((F.μ_left _ _ _).comp (F.H_left _ _ _ _)) ?_ x
  intro x₀
  refine F.ext_pt
    (fun y => F.μ a b (F.H c d k (F.pt x₀) y) (F.H c d k z w))
    (fun y => F.μ c d (F.H a b h (F.pt x₀) z) (F.H a b h y w))
    ((F.μ_left _ _ _).comp (F.H_right _ _ _ _)) ((F.μ_right _ _ _).comp (F.H_left _ _ _ _)) ?_ y
  intro y₀
  refine F.ext_pt
    (fun z => F.μ a b (F.H c d k (F.pt x₀) (F.pt y₀)) (F.H c d k z w))
    (fun z => F.μ c d (F.H a b h (F.pt x₀) z) (F.H a b h (F.pt y₀) w))
    ((F.μ_right _ _ _).comp (F.H_left _ _ _ _)) ((F.μ_left _ _ _).comp (F.H_right _ _ _ _)) ?_ z
  intro z₀
  refine F.ext_pt
    (fun w => F.μ a b (F.H c d k (F.pt x₀) (F.pt y₀)) (F.H c d k (F.pt z₀) w))
    (fun w => F.μ c d (F.H a b h (F.pt x₀) (F.pt z₀)) (F.H a b h (F.pt y₀) w))
    ((F.μ_right _ _ _).comp (F.H_right _ _ _ _)) ((F.μ_right _ _ _).comp (F.H_right _ _ _ _)) ?_ w
  intro w₀
  simp only [F.H_pt, F.μ_pt]
  apply congrArg F.raw
  dsimp only [halfVec]
  simp only [div_eq_mul_inv, smul_add, smul_smul]
  module

theorem swap_mix (a b c d : 𝕜) (h : ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1)
    (ha : a = b*c) (x y z : F.P) :
    F.μ (a/2) b x (F.H c d h y z) =
    F.μ (a/2) b y (F.H c d h x z) := by
  refine F.ext_pt
    (fun x => F.μ (a/2) b x (F.H c d h y z))
    (fun x => F.μ (a/2) b y (F.H c d h x z))
    (F.μ_left _ _ _) ((F.μ_right _ _ _).comp (F.H_left _ _ _ _)) ?_ x
  intro x₀
  refine F.ext_pt
    (fun y => F.μ (a/2) b (F.pt x₀) (F.H c d h y z))
    (fun y => F.μ (a/2) b y (F.H c d h (F.pt x₀) z))
    ((F.μ_right _ _ _).comp (F.H_left _ _ _ _)) (F.μ_left _ _ _) ?_ y
  intro y₀
  refine F.ext_pt
    (fun z => F.μ (a/2) b (F.pt x₀) (F.H c d h (F.pt y₀) z))
    (fun z => F.μ (a/2) b (F.pt y₀) (F.H c d h (F.pt x₀) z))
    ((F.μ_right _ _ _).comp (F.H_right _ _ _ _)) ((F.μ_right _ _ _).comp (F.H_right _ _ _ _)) ?_ z
  intro z₀
  simp only [F.H_pt, F.μ_pt]
  apply congrArg F.raw
  dsimp only [halfVec]
  rw [ha]
  simp only [div_eq_mul_inv, smul_add, smul_smul]
  module

theorem proj_one (q r : F.P) : F.μ 1 0 q r = q.val := by
  refine F.ext_pt (fun x => F.μ 1 0 x r) (fun x => x.val)
    (F.μ_left _ _ _) continuous_subtype_val ?_ q
  intro u
  funext z
  rw [F.μ_pt_left, mul_zero, F.at_zero, mul_one]; rfl

end Hanson.Data
