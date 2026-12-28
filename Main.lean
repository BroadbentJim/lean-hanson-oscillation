import Main.Criterion
import Main.Canonical

noncomputable section
namespace Hanson
open Logic
universe u v w
variable {S : Type v} {L : Lang.{v,w} S} {M : Model.{u,v,w} L}
  {K X : Type*} [RCLike K] [NormedAddCommGroup X] [CompleteSpace X]
  [NormedSpace K X] [NormedSpace ℝ X] [IsScalarTower ℝ K X]

/-- The argument uses only the absence of an order pattern in the given model. -/
theorem theorem11_local (B : BallInterp M X) (h : StableAt M)
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    OscStable K (predOnBall B φ z) :=
  proposition62 (norm_stable h B) _ (pred_uc B φ z) (radial_dl B h φ z)

/-- Theorem 1.1. The second context carries all parameters, including parameters
from other sorts. The choice of the subspace is made in the original X. -/
theorem theorem11_proved (B : Banach M K X) (h : Stable.{u,v,w} (theory M))
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    OscStable K (fun x => φ.eval M (B.e x,z)) :=
  theorem11_local B.fragment (h M rfl) φ z

/-- An explicit statement for the sphere of an arbitrary closed infinite-dimensional
subspace. The conclusion uses real supremum, including when K is complex. -/
theorem theorem11_sSup (B : Banach M K X) (h : Stable.{u,v,w} (theory M))
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c)
    (Y : Submodule K X) (hY : IsClosed (Y : Set X)) (hI : ¬ FiniteDimensional K Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Z : Submodule K X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬ FiniteDimensional K Z ∧
      sSup {d : ℝ | ∃ x y : Ball X, x.val ∈ Z ∧ y.val ∈ Z ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
        d = |(φ.eval M (B.e x,z)).val - (φ.eval M (B.e y,z)).val|} < ε :=
  theorem11_proved B h φ z Y hY hI ε he

/-- Bounded real truth values, expressed by an affine decoding of the
unit-interval truth value. No positivity assumption on the slope is needed. -/
theorem theorem11_affine (B : Banach M K X) (h : Stable.{u,v,w} (theory M))
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c)
    (a b : ℝ) (Y : Submodule K X) (hY : IsClosed (Y : Set X)) (hI : ¬ FiniteDimensional K Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Z : Submodule K X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬ FiniteDimensional K Z ∧
      sSup {d : ℝ | ∃ x y : Ball X, x.val ∈ Z ∧ y.val ∈ Z ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
        d = |(a * (φ.eval M (B.e x,z)).val + b) - (a * (φ.eval M (B.e y,z)).val + b)|} < ε := by
  let δ := ε/(|a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Z,hz,hc,hi,hs⟩ := theorem11_sSup B h φ z Y hY hI hd
  have hlt : |a| * δ < ε := by
    have ht : δ*(|a|+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨Z,hz,hc,hi,lt_of_le_of_lt (Real.sSup_le ?_ (by positivity)) hlt⟩
  rintro d ⟨x,y,hx,hy,hx1,hy1,rfl⟩
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ hs.le
  refine le_csSup ?_ ⟨x,y,hx,hy,hx1,hy1,rfl⟩
  refine ⟨1,?_⟩
  rintro d ⟨v,w,_,_,_,_,rfl⟩
  have hv := (φ.eval M (B.e v,z)).property
  have hw := (φ.eval M (B.e w,z)).property
  rw [abs_le]
  constructor <;> linarith [hv.1,hv.2,hw.1,hw.2]

end Hanson
