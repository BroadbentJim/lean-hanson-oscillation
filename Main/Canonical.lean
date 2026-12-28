import Main.Language
noncomputable section
namespace Hanson.Logic
universe u v

inductive Fn (K : Type v) : Ctx Unit → Unit → Type v
  | sigma {n} (a : Fin n → K) : Fn K (args () n) ()
inductive Rel (K : Type v) : Ctx Unit → Type v
  | norm {n} (a : Fin n → K) : Rel K (args () n)

def baseLang (K : Type v) : Lang Unit := ⟨Fn K,Rel K⟩

variable {X : Type u} [NormedAddCommGroup X] [CompleteSpace X]
def ballSpace (X : Type u) [NormedAddCommGroup X] [CompleteSpace X] : SortSpace where
  carrier := Ball X
  metric := inferInstance
  complete := (isClosed_le continuous_norm (continuous_const (y := (1:ℝ))) :
    IsClosed {x : X | ‖x‖ ≤ 1}).completeSpace_coe
  inhabited := ⟨⟨0,by simp⟩⟩
  bounded := by
    apply Metric.isBounded_iff.mpr
    refine ⟨2,?_⟩
    intro x _ y _
    change dist x.val y.val ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [x.property,y.property])

abbrev Inputs (X : Type u) [NormedAddCommGroup X] [CompleteSpace X] (n : ℕ) :=
  Env (fun _ : Unit => ballSpace X) (args () n)

def coord : (n : ℕ) → Inputs X n → Fin n → Ball X
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cases x.1 (coord n x.2)

theorem coord_tuple (n : ℕ) (x : Fin n → Ball X) :
    coord n (tuple (D := fun _ : Unit => ballSpace X) (s := ()) n x) = x := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (fun j => x j.succ)) i

theorem coord_uc (n : ℕ) (i : Fin n) : UniformContinuous (fun x : Inputs X n => coord n x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact uniformContinuous_fst
    | succ i => exact (ih i).comp uniformContinuous_snd

variable {K : Type v} [RCLike K] [NormedSpace K X]
theorem combination_uc {n} (a : Fin n → K) :
    UniformContinuous (fun x : Inputs X n => combination a (coord n x)) := by
  unfold combination
  suffices ∀ s : Finset (Fin n), UniformContinuous
      (fun x : Inputs X n => ∑ i ∈ s, a i • (coord n x i).val) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact uniformContinuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((uniformContinuous_subtype_val.comp (coord_uc _ _)).const_smul _).add ih

def normVal {n} (a : Fin n → K) (x : Inputs X n) : Value :=
  ⟨‖combination a (coord n x)‖ / denom a,by
    have hp : 0 < denom a := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨div_nonneg (norm_nonneg _) hp.le,?_⟩
    rw [div_le_iff₀ hp,one_mul]
    apply le_trans (norm_sum_le _ _)
    apply le_trans _ (le_max_right _ _)
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (coord n x i).property⟩

variable [NormedSpace ℝ X]
def baseModel (K : Type v) (X : Type u) [RCLike K] [NormedAddCommGroup X] [CompleteSpace X]
    [NormedSpace K X] [NormedSpace ℝ X] : Model.{u} (baseLang K) where
  D _ := ballSpace X
  fn := fun {_ _} f => match (show Fn K _ _ from f) with
    | .sigma a => fun x => retract (combination a (coord _ x))
  rel := fun {_} p => match (show Rel K _ from p) with
    | .norm a => normVal a
  fnUC := by
    intro c s f
    change Fn K c s at f
    cases f with
    | sigma a => exact retract_uc.comp (combination_uc a)
  relUC := by
    intro c p
    change Rel K c at p
    cases p with
    | norm a =>
      exact UniformContinuous.subtype_mk
        (by
          simp only [div_eq_inv_mul]
          exact (uniformContinuous_norm.comp (combination_uc a)).const_smul (denom a)⁻¹) _

def baseBanach (K : Type v) (X : Type u) [RCLike K] [NormedAddCommGroup X] [CompleteSpace X]
    [NormedSpace K X] [NormedSpace ℝ X] : Banach (baseModel K X) K X where
  s := ()
  e := IsometryEquiv.refl _
  norm a := .rel (Rel.norm a)
  sigma a := .app (Fn.sigma a)
  norm_eval := by
    intro n a x
    change ‖combination a (coord n (tuple (D := fun _ : Unit => ballSpace X) (s := ()) n x))‖ / _ = _
    rw [coord_tuple]
  sigma_eval := by
    intro n a x
    change retract (combination a (coord n (tuple (D := fun _ : Unit => ballSpace X) (s := ()) n x))) = _
    rw [coord_tuple]; rfl
end Hanson.Logic
