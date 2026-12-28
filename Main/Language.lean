import Main.Bridge
noncomputable section
namespace Hanson.Logic
universe u v w
variable {S : Type v} {L : Lang.{v,w} S} {M : Model.{u,v,w} L}
variable {X K : Type*} [NormedAddCommGroup X] [RCLike K] [NormedSpace K X]

def args (s : S) : ℕ → Ctx S
  | 0 => .empty
  | n+1 => .pair (.atom s) (args s n)

def tuple {D : S → SortSpace} {s : S} :
    (n : ℕ) → (Fin n → (D s).carrier) → Env D (args s n)
  | 0, _ => PUnit.unit
  | n+1, x => (x 0,tuple n (fun i => x i.succ))

def combination {n : ℕ} (a : Fin n → K) (x : Fin n → Ball X) := ∑ i, a i • (x i).val
def denom {n : ℕ} (a : Fin n → K) := max 1 (∑ i, ‖a i‖)

variable [NormedSpace ℝ X]
/-- A presentation of the full ball language inside an arbitrary expansion.
The norm predicates use a fixed bounded encoding for each coefficient list. -/
structure Banach (M : Model L) (K X : Type*) [RCLike K] [NormedAddCommGroup X]
    [NormedSpace K X] [NormedSpace ℝ X] where
  s : S
  e : Ball X ≃ᵢ (M.D s).carrier
  norm : ∀ {n}, (Fin n → K) → Formula L (args s n)
  sigma : ∀ {n}, (Fin n → K) → Term L (args s n) (.atom s)
  norm_eval : ∀ {n} (a : Fin n → K) (x : Fin n → Ball X),
    ((norm a).eval M (tuple (D := M.D) (s := s) n (e ∘ x))).val =
      ‖combination a x‖ / denom a
  sigma_eval : ∀ {n} (a : Fin n → K) (x : Fin n → Ball X),
    (sigma a).eval M (tuple (D := M.D) (s := s) n (e ∘ x)) =
      e (retract (combination a x))

variable [IsScalarTower ℝ K X]
def Banach.fragment (B : Banach M K X) : BallInterp M X where
  s := B.s
  e := B.e
  normSum := .sub (B.norm (fun _ : Fin 2 => 1)) (.pair .fst (.pair .snd .nil))
  sigma n := .comp (B.sigma (fun _ : Fin 2 => ((n : ℝ) : K))) (.pair .fst (.pair .snd .nil))
  norm_eval := by
    intro x y
    have h := B.norm_eval (fun _ : Fin 2 => 1) ![x,y]
    have he : denom (fun _ : Fin 2 => (1:K)) = 2 := by
      unfold denom; rw [Fin.sum_univ_two,norm_one];norm_num
    rw [he,combination,Fin.sum_univ_two,one_smul,one_smul] at h
    exact h
  sigma_eval := by
    intro n x y
    have h := B.sigma_eval (fun _ : Fin 2 => ((n : ℝ) : K)) ![x,y]
    rw [combination,Fin.sum_univ_two,← smul_add,← RCLike.real_smul_eq_coe_smul] at h
    exact h

end Hanson.Logic
