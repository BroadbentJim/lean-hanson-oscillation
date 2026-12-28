import Main.Product
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E]
theorem exteq {Y : Type*} [TopologicalSpace Y] [T2Space Y] (f g : Ty E → Y)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ u, f (pt u) = g (pt u)) (p : Ty E) :
    f p = g p := extend (P := fun x => f x = g x) (isClosed_eq hf hg) h p

section
variable [SeparableSpace E] [Fact (NormStable (X := E))]
local infixl:70 " ⋆ " => op

@[simp] theorem zero_op (p : Ty E) : pt 0 ⋆ p = p := by
  apply Subtype.ext
  funext x
  rw [opt, add_zero]

@[simp] theorem op_zero (p : Ty E) : p ⋆ pt 0 = p := by rw [comm,zero_op]

theorem assoc (p q r : Ty E) : p ⋆ q ⋆ r = p ⋆ (q ⋆ r) := by
  refine exteq (fun s => s ⋆ q ⋆ r) (fun s => s ⋆ (q ⋆ r))
    ((left r).comp (left q)) (left _) ?_ p
  intro u
  refine exteq (fun s => pt u ⋆ s ⋆ r) (fun s => pt u ⋆ (s ⋆ r))
    ((left r).comp (right _)) ((right _).comp (left _)) ?_ q
  intro v
  apply Subtype.ext
  funext x
  rw [opp,opt,opt,opt,add_assoc]

theorem shuf (p q r s : Ty E) : p ⋆ q ⋆ (r ⋆ s) = p ⋆ r ⋆ (q ⋆ s) := by
  rw [assoc, ← assoc q, comm q r, assoc r, assoc]

theorem op_le {p q : Ty E} (h : ∀ x, p.val x ≤ q.val x) (r : Ty E) (x : E) :
    (p ⋆ r).val x ≤ (q ⋆ r).val x := by
  refine extend (P := fun s => (p ⋆ s).val x ≤ (q ⋆ s).val x)
    (isClosed_le ((ev x).comp (right _)) ((ev x).comp (right _))) ?_ r
  intro u
  rw [comm,comm q,opt,opt]
  exact h _

theorem op_dist {p q : Ty E} {c : ℝ} (h : ∀ x, dist (p.val x) (q.val x) ≤ c)
    (r : Ty E) (x : E) : dist ((p ⋆ r).val x) ((q ⋆ r).val x) ≤ c := by
  refine extend (P := fun s => dist ((p ⋆ s).val x) ((q ⋆ s).val x) ≤ c)
    (isClosed_le (((ev x).comp (right _)).dist ((ev x).comp (right _))) continuous_const) ?_ r
  intro u
  rw [comm,comm q,opt,opt]
  exact h _

theorem op_bound (p q : Ty E) (x : E) : dist ((p ⋆ q).val x) (q.val x) ≤ mass p := by
  refine extend (P := fun r => dist ((r ⋆ q).val x) (q.val x) ≤ mass r)
    (isClosed_le (((ev x).comp (left _)).dist continuous_const) mc) ?_ p
  intro u
  rw [opt,mp]
  exact (lip q _ _).trans (by rw [dist_eq_norm,add_sub_cancel_left])

theorem mass_add (p q : Ty E) : mass (p ⋆ q) ≤ mass p + mass q := by
  have h := op_bound p q 0
  rw [Real.dist_eq] at h
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

end

section
variable {K : Type*} [NormedField K] [NormedSpace K E]

open Classical in
def dr (a : K) (q : Ty E) (x : E) :=
  if a = 0 then ‖x‖ else ‖a‖ * q.val (a⁻¹ • x)

theorem dr_pt (a : K) (u x : E) : dr a (pt u) x = ‖x + a • u‖ := by
  by_cases h : a = 0
  · simp [dr,h]
  simp only [dr,ite_eq_right h,pt,tr]
  rw [← norm_smul,smul_add,smul_inv_smul₀ h]

theorem dr_c (a : K) (x : E) : Continuous fun q : Ty E => dr a q x := by
  by_cases h : a = 0
  · simp [dr,h]; exact continuous_const
  simp only [dr,ite_eq_right h]
  exact continuous_const.mul (ev _)

def d (a : K) (q : Ty E) : Ty E := ⟨dr a q,by
  refine extend (P := fun p => dr a p ∈ closure (range tr))
    (isClosed_closure.preimage (continuous_pi (dr_c a))) ?_ q
  intro u
  exact subset_closure ⟨a • u,funext fun x => (dr_pt _ _ _).symm⟩⟩

theorem dc (a : K) : Continuous (d a (E := E)) :=
  (continuous_pi (dr_c a)).subtype_mk _
@[simp] theorem dp (a : K) (u : E) : d a (pt u) = pt (a • u) :=
  Subtype.ext (funext (dr_pt a u))
@[simp] theorem dm (a : K) (q : Ty E) : mass (d a q) = ‖a‖ * mass q :=
  exteq (fun p => mass (d a p)) (fun p => ‖a‖ * mass p) (mc.comp (dc a))
    (continuous_const.mul mc) (by intro u; simp [norm_smul]) q
@[simp] theorem dz (q : Ty E) : d (0 : K) q = pt 0 :=
  exteq (d (0 : K)) (fun _ => pt 0) (dc _) continuous_const (by intro u; simp) q
@[simp] theorem d_one (q : Ty E) : d (1 : K) q = q :=
  exteq (d (1 : K)) id (dc _) continuous_id (by intro u; simp) q
theorem dd (a b : K) (q : Ty E) : d a (d b q) = d (a*b) q :=
  exteq (fun p => d a (d b p)) (d (a*b)) ((dc a).comp (dc b)) (dc _)
    (by intro u; simp [smul_smul]) q

theorem dlip (a b : K) (q : Ty E) (x : E) :
    dist ((d a q).val x) ((d b q).val x) ≤ dist a b * mass q := by
  refine extend (P := fun p => dist ((d a p).val x) ((d b p).val x) ≤ dist a b * mass p)
    (isClosed_le (((ev x).comp (dc _)).dist ((ev x).comp (dc _))) (continuous_const.mul mc)) ?_ q
  intro u
  rw [dp,dp,mp]
  exact (dist_norm_norm_le (x+a • u) (x+b • u)).trans
    (by rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,dist_eq_norm])

theorem d_joint : Continuous fun z : K × Ty E => d z.1 z.2 := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  apply continuous_iff_continuousAt.mpr
  intro z
  have h : Tendsto (fun y : K × Ty E => (d z.1 y.2).val x) (𝓝 z)
      (𝓝 ((d z.1 z.2).val x)) := (((ev _).comp (dc _)).comp continuous_snd).tendsto _
  apply tendsto_of_tendsto_of_dist h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun y => dlip z.1 y.1 y.2 x) ?_
  simpa using! (show Tendsto (fun y : K × Ty E => dist z.1 y.1 * mass y.2) (𝓝 z)
      (𝓝 (dist z.1 z.1 * mass z.2)) from
    ((continuous_const.dist continuous_fst).mul (mc.comp continuous_snd) :
      Continuous (fun y : K × Ty E => dist z.1 y.1 * mass y.2)).tendsto z)

variable [SeparableSpace E] [Fact (NormStable (X := E))]
theorem dop (a : K) (p q : Ty E) : d a (op p q) = op (d a p) (d a q) := by
  refine exteq (fun s => d a (op s q)) (fun s => op (d a s) (d a q))
    ((dc _).comp (left _)) ((left _).comp (dc _)) ?_ p
  intro u
  refine exteq (fun s => d a (op (pt u) s)) (fun s => op (d a (pt u)) (d a s))
    ((dc _).comp (right _)) ((right _).comp (dc _)) ?_ q
  intro v
  simp [smul_add]
end
end Hanson.KM
