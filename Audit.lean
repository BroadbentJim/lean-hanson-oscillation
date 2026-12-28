import Main
open Hanson Hanson.Logic
open scoped ENNReal
#print Hanson.Logic.Ctx
#print Hanson.Logic.Term
#print Hanson.Logic.Formula
#print Hanson.Logic.Formula.eval
#print Hanson.Logic.Model
#print Hanson.Logic.theory
#print Hanson.Logic.StableAt
#print Hanson.Logic.Stable
#print Hanson.Logic.Banach
#print Hanson.KMStable
#print Hanson.ContainsLp
#print Hanson.OscStable
#print Hanson.sphereOsc
#check Hanson.krivineMaurey
#check Hanson.theorem11_local
#check Hanson.theorem11_proved
#check Hanson.theorem11_sSup
#check Hanson.theorem11_affine
#print axioms Hanson.theorem12_proved
#print axioms Hanson.theorem12_sSup
#print axioms Hanson.transfer
#print axioms Hanson.StableMatrix.commutes
#print axioms Hanson.Logic.Formula.uc
#print axioms Hanson.Logic.stable_commutes
#print axioms Hanson.Logic.norm_stable
#print axioms Hanson.Logic.radial_dl
#print axioms Hanson.Logic.baseBanach
#print axioms Hanson.KM.norm_matrix
#print axioms Hanson.KM.left
#print axioms Hanson.KM.round_cone
#print axioms Hanson.KM.taper
#print axioms Hanson.KM.taper_mix
#print axioms Hanson.KM.approximate
#print axioms Hanson.KM.eigen
#print axioms Hanson.KM.exponent
#print axioms Hanson.KM.Ray.power
#print axioms Hanson.KM.noIdem
#print axioms Hanson.KM.power_exists
#print axioms Hanson.KM.select
#print axioms Hanson.KM.estimates
#print axioms Hanson.KM.embedding
#print axioms Hanson.KM.separableKM
#print axioms Hanson.km_iff
#print axioms Hanson.krivineMaurey
#print axioms Hanson.hereditary
#print axioms Hanson.proposition62
#print axioms Hanson.theorem11_local
#print axioms Hanson.theorem11_proved
#print axioms Hanson.theorem11_sSup
#print axioms Hanson.theorem11_affine

universe u v w
variable {S : Type v} {L : Lang.{v,w} S} {M : Model.{u,v,w} L}

-- Expanded model-local version without theory machinery or analytic hypotheses.
example {K X : Type*} [RCLike K] [NormedAddCommGroup X] [CompleteSpace X]
    [NormedSpace K X] [NormedSpace ℝ X] [IsScalarTower ℝ K X] (B : Banach M K X)
    (h : ∀ {a b : Ctx S} (ψ : Formula L (.pair a b))
      (u : ℕ → Env M.D a) (v : ℕ → Env M.D b) (η : ℝ), 0 < η →
      ∃ i j : ℕ, i < j ∧ dist (ψ.eval M (u i,v j)) (ψ.eval M (u j,v i)) < η)
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c)
    (Y : Submodule K X) (hy : IsClosed (Y : Set X)) (hi : ¬ FiniteDimensional K Y)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Z : Submodule K X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬ FiniteDimensional K Z ∧
      sSup {d : ℝ | ∃ x y : {x : X // ‖x‖ ≤ 1}, x.val ∈ Z ∧ y.val ∈ Z ∧
        ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
        d = |(φ.eval M (B.e x,z)).val - (φ.eval M (B.e y,z)).val|} < ε :=
  theorem11_local B.fragment h φ z Y hy hi ε he

example (X : Type*) [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace ℝ X]
    (hs : KMStable X) (hi : ¬ FiniteDimensional ℝ X) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ ⊤ ∧
      ∃ J : lp (fun _ : ℕ => ℝ) p →L[ℝ] X, ∀ x, ‖x‖ ≤ ‖J x‖ := by
  obtain ⟨p,hp,hf,J,_,hb⟩ := krivineMaurey hs hi
  exact ⟨p,hp,hf,J,hb⟩

example (X : Type*) [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace ℝ X]
    (B : Banach M ℝ X) (h : Stable.{u,v,w} (theory M))
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    OscStable ℝ (fun x => φ.eval M (B.e x,z)) :=
  theorem11_proved B h φ z

example (X : Type*) [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace ℂ X]
    (hs : KMStable X) (hi : ¬ FiniteDimensional ℂ X) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ ⊤ ∧
      ∃ J : lp (fun _ : ℕ => ℂ) p →L[ℂ] X, ∀ x, ‖x‖ ≤ ‖J x‖ := by
  obtain ⟨p,hp,hf,J,_,hb⟩ := krivineMaurey hs hi
  exact ⟨p,hp,hf,J,hb⟩

example (X : Type*) [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] (B : Banach M ℂ X) (h : Stable.{u,v,w} (theory M))
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) :
    OscStable ℂ (fun x => φ.eval M (B.e x,z)) :=
  theorem11_proved B h φ z
