import Main.Semantics
import Main.Transfer

noncomputable section
open scoped ENNReal
namespace Hanson

def NormStable {X : Type*} [NormedAddCommGroup X] : Prop :=
  ∀ x y : ℕ → X, BddSeq x → BddSeq y →
    ∃ (c : ℝ) (A : ℕ → ℕ → Value), 0 < c ∧ Commutes A ∧
      ∀ i j, ‖x i + y j‖ = c * (A i j).val

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem scale_pair {x y : ℕ → X} (hx : BddSeq x) (hy : BddSeq y) :
    ∃ (n : ℕ) (a b : ℕ → Ball X), 0 < (n : ℝ) ∧
      ∀ i j, x i + y j = (n : ℝ) • ((a i).val + (b j).val) := by
  obtain ⟨R,hR⟩ := hx
  obtain ⟨T,hT⟩ := hy
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (max R T))
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have bound (z : X) (hz : ‖z‖ ≤ max R T) : ‖(n : ℝ)⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hz.trans ((le_max_right _ _).trans hn.le)
  refine ⟨n,fun i => ⟨_,bound _ ((hR i).trans (le_max_left _ _))⟩,
    fun j => ⟨_,bound _ ((hT j).trans (le_max_right _ _))⟩,hp,?_⟩
  intro i j
  simp only [smul_add,smul_inv_smul₀ hp.ne']

namespace Logic
universe u v w
variable {S : Type v} {L : Lang.{v,w} S} {M : Model.{u,v,w} L}

/-- The two fragments of the ball language used by the proof. -/
structure BallInterp (M : Model L) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  s : S
  e : Ball X ≃ᵢ (M.D s).carrier
  normSum : Formula L (.pair (.atom s) (.atom s))
  norm_eval : ∀ x y, (normSum.eval M (e x,e y)).val = ‖x.val + y.val‖ / 2
  sigma : ℕ → Term L (.pair (.atom s) (.atom s)) (.atom s)
  sigma_eval : ∀ n x y, (sigma n).eval M (e x,e y) =
    e (retract ((n : ℝ) • (x.val + y.val)))

variable (B : BallInterp M X)

theorem norm_stable (h : StableAt M) (B : BallInterp M X) :
    NormStable (X := X) := by
  intro x y hx hy
  obtain ⟨n,a,b,hp,he⟩ := scale_pair hx hy
  refine ⟨(n : ℝ)*2,_,by positivity,stable_commutes M h B.normSum (B.e ∘ a) (B.e ∘ b),?_⟩
  intro i j
  change ‖x i + y j‖ = (n : ℝ)*2*(B.normSum.eval M (B.e (a i),B.e (b j))).val
  rw [B.norm_eval, he i j, norm_smul, Real.norm_eq_abs,abs_of_pos hp]
  ring

variable {c : Ctx S}
def predOnBall (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) (x : Ball X) :=
  φ.eval M (B.e x,z)

theorem pred_uc (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    UniformContinuous (predOnBall B φ z) :=
  (φ.uc M).comp (B.e.isometry.uniformContinuous.prodMk uniformContinuous_const)

theorem radial_dl (h : StableAt M)
    (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    DoubleLimit (predOnBall B φ z ∘ retract) := by
  intro x y hx hy
  obtain ⟨n,a,b,_,he⟩ := scale_pair hx hy
  let d := Ctx.atom B.s
  let ψ : Formula L (.pair (.pair d c) d) :=
    .sub φ (.pair (.comp (B.sigma n) (.pair (.comp .fst .fst) .snd)) (.comp .snd .fst))
  have ht := stable_commutes M h ψ (fun i => (B.e (a i),z)) (fun j => B.e (b j))
  have eq : (fun i j => (predOnBall B φ z ∘ retract) (x i + y j)) =
      (fun i j => ψ.eval M ((B.e (a i),z),B.e (b j))) := by
    funext i j
    change φ.eval M (B.e (retract (x i + y j)),z) =
      φ.eval M ((B.sigma n).eval M (B.e (a i),B.e (b j)),z)
    rw [B.sigma_eval,he]
  rw [eq]
  exact ht

end Logic
end Hanson
