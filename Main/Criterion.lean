import Main.Subspace
open Filter Topology
noncomputable section
namespace Hanson
variable {E : Type*} [NormedAddCommGroup E]

def realLim (U : Ultrafilter ℕ) (f : ℕ → ℝ) := (U : Filter ℕ).limUnder f

def KMStable (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ x y : ℕ → E, BddSeq x → BddSeq y → ∀ U V : Ultrafilter ℕ, Free U → Free V →
    realLim U (fun i => realLim V (fun j => ‖x i + y j‖)) =
    realLim V (fun j => realLim U (fun i => ‖x i + y j‖))

theorem realLim_scale (U : Ultrafilter ℕ) (c : ℝ) (a : ℕ → Value) :
    realLim U (fun i => c*(a i).val) = c*(uLim U a).val :=
  (((continuous_subtype_val.tendsto _).comp (tendsto_uLim U a)).const_mul c).limUnder_eq

theorem real_criterion (A : ℕ → ℕ → Value) {c : ℝ} (hc : 0 < c)
    {x y : ℕ → E} (he : ∀ i j, ‖x i + y j‖ = c*(A i j).val) :
    Commutes A ↔ ∀ U V : Ultrafilter ℕ, Free U → Free V →
      realLim U (fun i => realLim V (fun j => ‖x i + y j‖)) =
      realLim V (fun j => realLim U (fun i => ‖x i + y j‖)) := by
  unfold Commutes
  apply forall_congr'
  intro U
  apply forall_congr'
  intro V
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  simp only [he,realLim_scale, mul_right_inj' hc.ne',Subtype.val_inj]

theorem km_iff : KMStable E ↔ NormStable (X := E) := by
  constructor
  · intro h x y hx hy
    obtain ⟨R,hr⟩ := hx
    obtain ⟨T,ht⟩ := hy
    let c := max 1 (R+T)
    have hp : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    let A (i j : ℕ) : Value := ⟨‖x i+y j‖/c,div_nonneg (norm_nonneg _) hp.le,by
      rw [div_le_iff₀ hp,one_mul]
      exact (norm_add_le _ _).trans ((add_le_add (hr _) (ht _)).trans (le_max_right _ _))⟩
    have he (i j) : ‖x i+y j‖ = c*(A i j).val := (mul_div_cancel₀ _ hp.ne').symm
    exact ⟨c,A,hp,(real_criterion A hp he).mpr (h x y ⟨R,hr⟩ ⟨T,ht⟩),he⟩
  · intro h x y hx hy
    obtain ⟨c,A,hc,hA,he⟩ := h x y hx hy
    exact (real_criterion A hc he).mp hA

theorem krivineMaurey {K : Type*} [RCLike K] [NormedSpace K E] [CompleteSpace E]
    (hs : KMStable E) (hi : ¬ FiniteDimensional K E) :
    ContainsLp (⊤ : Submodule K E) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ K E
  exact krivine_maurey (km_iff.mp hs) hi
end Hanson
