import Main

open Hanson Hanson.Logic Filter Topology
open scoped ENNReal
noncomputable section
namespace Independent
universe u v w
variable {S : Type v} {L : Lang.{v,w} S} {M : Model.{u,v,w} L}
  {K X : Type*} [RCLike K] [NormedAddCommGroup X] [CompleteSpace X] [NormedSpace K X]

/-- A literal closed copy, with no use of ContainsLp in the statement. -/
theorem closedCopy (hi : ¬ FiniteDimensional K X)
    (hs : ∀ x y : ℕ → X, (∃ R : ℝ, ∀ i, ‖x i‖ ≤ R) → (∃ R : ℝ, ∀ i, ‖y i‖ ≤ R) →
      ∀ U V : Ultrafilter ℕ, (∀ n, U ≠ pure n) → (∀ n, V ≠ pure n) →
        ∃ (r s : ℕ → ℝ) (t : ℝ),
          (∀ i, Tendsto (fun j => ‖x i + y j‖) (V : Filter ℕ) (𝓝 (r i))) ∧
          (∀ j, Tendsto (fun i => ‖x i + y j‖) (U : Filter ℕ) (𝓝 (s j))) ∧
          Tendsto r (U : Filter ℕ) (𝓝 t) ∧ Tendsto s (V : Filter ℕ) (𝓝 t)) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ ⊤ ∧
      ∃ J : lp (fun _ : ℕ => K) p →L[K] X, Function.Injective J ∧
        IsClosed (Set.range J) ∧ ∀ x y, dist x y ≤ dist (J x) (J y) := by
  have h : KMStable X := by
    intro x y hx hy U V hu hv
    obtain ⟨r,s,t,hr,hs',ht,ht'⟩ :=
      hs x y hx hy U V ((free_iff_nonprincipal _).mp hu) ((free_iff_nonprincipal _).mp hv)
    unfold realLim
    rw [funext (fun i => (hr i).limUnder_eq), funext (fun j => (hs' j).limUnder_eq),
      ht.limUnder_eq, ht'.limUnder_eq]
  obtain ⟨p,hp,hf,J,_,hJ⟩ := krivineMaurey h hi
  have hb (x y) : dist x y ≤ dist (J x) (J y) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hJ _
  have ha : AntilipschitzWith 1 J := by
    apply AntilipschitzWith.of_le_mul_dist
    simpa using hb
  exact ⟨p,hp,hf,J,ha.injective,ha.isClosed_range J.uniformContinuous,hb⟩

/-- Existence of the limits in both iterations, independently of stability. -/
theorem limits {E : Type*} [NormedAddCommGroup E] (x y : ℕ → E)
    (hx : BddSeq x) (hy : BddSeq y) (U V : Ultrafilter ℕ) :
    (∀ i, Tendsto (fun j => ‖x i+y j‖) (V : Filter ℕ)
      (𝓝 (realLim V (fun j => ‖x i+y j‖)))) ∧
    Tendsto (fun i => realLim V (fun j => ‖x i+y j‖)) (U : Filter ℕ)
      (𝓝 (realLim U (fun i => realLim V (fun j => ‖x i+y j‖)))) := by
  obtain ⟨R,hR⟩ := hx
  obtain ⟨T,hT⟩ := hy
  let c := max 1 (R+T)
  have hp : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let A (i j : ℕ) : Value := ⟨‖x i+y j‖/c,div_nonneg (norm_nonneg _) hp.le,by
    rw [div_le_iff₀ hp,one_mul]
    exact (norm_add_le _ _).trans ((add_le_add (hR _) (hT _)).trans (le_max_right _ _))⟩
  have e (i j : ℕ) : ‖x i+y j‖ = c*(A i j).val := (mul_div_cancel₀ _ hp.ne').symm
  simp only [e,realLim_scale]
  constructor
  · intro i
    exact ((continuous_subtype_val.tendsto _).comp (tendsto_uLim V (A i))).const_mul c
  · exact ((continuous_subtype_val.tendsto _).comp
      (tendsto_uLim U (fun i => uLim V (A i)))).const_mul c

variable [NormedSpace ℝ X] [IsScalarTower ℝ K X]

/-- A class can prescribe symbol moduli, sort metrics and any other admissibility rules.
The order-pattern assumption is written in negative form, with real absolute differences. -/
theorem restricted (C : Model.{u,v,w} L → Prop) (hm : C M)
    (B : Banach M K X)
    (h : ∀ N : Model.{u,v,w} L, C N → (∀ ψ : Formula L .empty,
        ψ.eval N PUnit.unit = ψ.eval M PUnit.unit) →
      ∀ {a b : Ctx S} (ψ : Formula L (.pair a b)) (δ : ℝ), 0 < δ →
        ¬ ∃ (x : ℕ → Env N.D a) (y : ℕ → Env N.D b),
          ∀ i j, i < j →
            δ ≤ |(ψ.eval N (x i,y j)).val - (ψ.eval N (x j,y i)).val|)
    {c : Ctx S} (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c)
    (Y : Submodule K X) (hY : IsClosed (Y : Set X)) (hi : ¬ FiniteDimensional K Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Z : Submodule K X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬ FiniteDimensional K Z ∧
      sSup {d : ℝ | ∃ x y : Ball X, x.val ∈ Z ∧ y.val ∈ Z ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
        d = |(φ.eval M (B.e x,z)).val - (φ.eval M (B.e y,z)).val|} < ε := by
  have hs : StableAt M := by
    intro a b ψ x y δ hd
    by_contra! hn
    apply h M hm (fun _ => rfl) ψ δ hd
    exact ⟨x,y,fun i j hij => by simpa only [Subtype.dist_eq,Real.dist_eq] using hn i j hij⟩
  exact theorem11_local B.fragment hs φ z Y hY hi ε he

/- The scaled metric on the ball is always expressible, even for an expansion. -/
omit [CompleteSpace X] [IsScalarTower ℝ K X] in
theorem ballDistance (B : Banach M K X) :
    ∃ ψ : Formula L (.pair (.atom B.s) (.atom B.s)),
      ∀ x y : Ball X, (ψ.eval M (B.e x,B.e y)).val = dist x y / 2 := by
  let a : Fin 2 → K := ![1,-1]
  refine ⟨.sub (B.norm a) (.pair .fst (.pair .snd .nil)), ?_⟩
  intro x y
  have h := B.norm_eval a ![x,y]
  have hd : denom a = 2 := by
    unfold denom a
    rw [Fin.sum_univ_two]
    norm_num
  rw [hd,combination,Fin.sum_univ_two] at h
  change (B.norm a |>.eval M (B.e x,(B.e y,PUnit.unit))).val = _
  rw [Subtype.dist_eq,dist_eq_norm,sub_eq_add_neg]
  change (B.norm a |>.eval M (B.e x,(B.e y,PUnit.unit))).val =
    ‖(1 : K) • x.val + (-1 : K) • y.val‖ / 2 at h
  simpa only [one_smul,neg_one_smul] using h

/-- Covers real-valued uniform limits of decoded formulas with varying finite
parameter contexts. Only the local condition on the original model is used. -/
theorem uniformClosure (B : Banach M K X) (hs : StableAt M)
    (g : Ball X → ℝ)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (c : Ctx S)
      (φ : Formula L (.pair (.atom B.s) c)) (z : Env M.D c) (a b : ℝ),
      ∀ x : Ball X, |g x - (a * (φ.eval M (B.e x,z)).val + b)| ≤ δ)
    (Y : Submodule K X) (hY : IsClosed (Y : Set X)) (hi : ¬ FiniteDimensional K Y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Z : Submodule K X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧ ¬ FiniteDimensional K Z ∧
      sSup {d : ℝ | ∃ x y : Ball X, x.val ∈ Z ∧ y.val ∈ Z ∧ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 ∧
        d = |g x - g y|} < ε := by
  obtain ⟨c,φ,z,a,b,h⟩ := approx (ε/4) (by positivity)
  let f := predOnBall B.fragment φ z
  let δ := ε/4 / (|a|+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Z,hz,hc,hI,hg⟩ := theorem11_local B.fragment hs φ z Y hY hi δ hd
  have hm : |a| * δ ≤ ε/4 := by
    have ht : δ*(|a|+1) = ε/4 := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨Z,hz,hc,hI,lt_of_le_of_lt (Real.sSup_le ?_ (by positivity : 0 ≤ 3*ε/4))
    (by linarith)⟩
  rintro d ⟨x,y,hx,hy,hx1,hy1,rfl⟩
  have hxy : |(f x).val - (f y).val| ≤ δ := by
    refine le_trans ?_ hg.le
    refine le_csSup ?_ ⟨x,y,hx,hy,hx1,hy1,rfl⟩
    refine ⟨1,?_⟩
    rintro d ⟨v,w,_,_,_,_,rfl⟩
    change |(f v).val - (f w).val| ≤ 1
    rw [abs_le]
    constructor <;> linarith [(f v).property.1,(f v).property.2,(f w).property.1,(f w).property.2]
  have ha : |a * ((f x).val - (f y).val)| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)).trans hm
  change ∀ x : Ball X, |g x - (a * (f x).val + b)| ≤ ε / 4 at h
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h x)).1,(abs_le.mp (h x)).2,
    (abs_le.mp (h y)).1,(abs_le.mp (h y)).2,(abs_le.mp ha).1,(abs_le.mp ha).2]

#print axioms ballDistance
#print axioms uniformClosure
#print axioms closedCopy
#print axioms limits
#print axioms restricted
end Independent
