import Hanson
import Mathlib.Tactic.Abel
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Hanson
variable {X : Type*} [NormedAddCommGroup X]

def rad (x : X) := max 1 ‖x‖
theorem rad_one (x : X) : 1 ≤ rad x := le_max_left _ _
theorem rad_pos (x : X) : 0 < rad x := zero_lt_one.trans_le (rad_one x)
theorem rad_norm (x : X) : ‖x‖ ≤ rad x := le_max_right _ _

variable [NormedSpace ℝ X]

def retract (x : X) : Ball X :=
  ⟨(rad x)⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (rad_pos x)),
      inv_mul_le_iff₀ (rad_pos x), mul_one]
    exact rad_norm x⟩

theorem retract_scale (x : X) : rad x • (retract x).val = x :=
  smul_inv_smul₀ (rad_pos x).ne' x

theorem retract_dist (x y : X) : dist (retract x) (retract y) ≤ 2 * dist x y := by
  have h : |rad x - rad y| ≤ dist x y := by
    rw [abs_le]
    have hxy := norm_sub_norm_le x y
    have hyx := norm_sub_norm_le y x
    rw [← dist_eq_norm] at hxy
    rw [← dist_eq_norm, dist_comm] at hyx
    have := dist_nonneg (x := x) (y := y)
    unfold rad
    simp only [max_def]; split_ifs <;> constructor <;> linarith
  change dist (retract x).val (retract y).val ≤ _
  rw [dist_eq_norm]
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) (rad_one x))
  rw [← Real.norm_of_nonneg (rad_pos x).le, ← norm_smul, smul_sub, retract_scale]
  have e : x - rad x • (retract y).val = (x-y) - (rad x - rad y) • (retract y).val := by
    rw [sub_smul, retract_scale]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (retract y).property).trans h)

theorem retract_uc : UniformContinuous (retract (X := X)) := by
  apply LipschitzWith.uniformContinuous (K := 2)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa using retract_dist x y

end Hanson
