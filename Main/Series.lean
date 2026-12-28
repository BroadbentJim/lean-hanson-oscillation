import Main.Select
open Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
def part (u : ℕ → E) (a : ℕ → K) (n : ℕ) := ∑ i ∈ Finset.range n, a i • u i
def total (r : ℝ) (a : ℕ → K) (n : ℕ) := ∑ i ∈ Finset.range n, ‖a i‖ ^ r

theorem total_nn (r : ℝ) (a : ℕ → K) (n : ℕ) : 0 ≤ total r a n :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

variable [NormedSpace ℝ E] [IsScalarTower ℝ K E] [SeparableSpace E]
    [Fact (NormStable (X := E))] {p : Ty E} {r : ℝ}

def Valid (p : Ty E) (r : ℝ) (u : ℕ → E) (K : Type*) [RCLike K] [NormedSpace K E] :=
  ∀ (n : ℕ) (a : ℕ → K) (b : ℝ), 0 ≤ b → total r a n + b^r ≤ 1 →
    dist ((d b p).val (part u a n)) ((total r a n + b^r)^r⁻¹) ≤ budget 1 n

theorem build (h : Power K p r) : ∃ u : ℕ → E, Valid p r u K := by
  classical
  have hr : 0 < r := zero_lt_one.trans_le h.hr
  let Y (s : Finset E) := Submodule.span K (s : Set E)
  have fy (s : Finset E) : FiniteDimensional K (Y s) := FiniteDimensional.span_of_finite _ s.finite_toSet
  choose v hv using fun (n : ℕ) (s : Finset E) =>
    select h (Y s) (sub_pos.mpr (budget_inc zero_lt_one n))
  let S : ℕ → Finset E := Nat.rec ∅ (fun n s => insert (v n s) s)
  let u (n : ℕ) := v n (S n)
  have mem (n : ℕ) (a : ℕ → K) : part u a n ∈ Y (S n) := by
    induction n with
    | zero => simp [part]
    | succ n ih =>
      rw [part,Finset.sum_range_succ]
      apply Submodule.add_mem
      · have hsub : Y (S n) ≤ Y (S (n+1)) := by
          apply Submodule.span_mono
          intro z hz
          exact Finset.mem_insert_of_mem (show z ∈ S n from hz)
        exact hsub ih
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))
  refine ⟨u,?_⟩
  intro n
  induction n with
  | zero =>
    intro a b hb hm
    simp only [total,part,Finset.range_zero,Finset.sum_empty,zero_add]
    rw [Real.rpow_rpow_inv hb hr.ne']
    change dist (mass (d b p)) b ≤ _
    rw [dm,h.unit,Real.norm_of_nonneg hb,mul_one,dist_self]
    simp [budget]
  | succ n ih =>
    intro a b hb hm
    have et : total r a (n+1) = total r a n + ‖a n‖^r := Finset.sum_range_succ _ _
    rw [et,add_assoc] at hm ⊢
    let t := radius r ‖a n‖ b
    have ht : 0 ≤ t := radius_nonneg (norm_nonneg _) hb
    have ep : t^r = ‖a n‖^r+b^r := radius_pow hr (norm_nonneg _) hb
    have hn := total_nn r a n
    have ha := Real.rpow_nonneg (norm_nonneg (a n)) r
    have hb0 := Real.rpow_nonneg hb r
    have ha1 : ‖a n‖ ≤ 1 :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hr).mp (by rw [Real.one_rpow];linarith)
    have hb1 : b ≤ 1 :=
      (Real.rpow_le_rpow_iff hb zero_le_one hr).mp (by rw [Real.one_rpow];linarith)
    have hx2 : ‖part u a n‖ ≤ 2 := by
      have e := ih a 0 le_rfl (by rw [Real.zero_rpow hr.ne'];linarith)
      rw [dz,Real.zero_rpow hr.ne',add_zero] at e
      have ex : (pt (0:E)).val (part u a n) = ‖part u a n‖ := by simp [pt,tr]
      rw [ex,Real.dist_eq] at e
      have hn1 : (total r a n)^r⁻¹ ≤ 1 := Real.rpow_le_one hn (by linarith) (by positivity)
      linarith [(abs_le.mp e).2,budget_lt zero_lt_one n]
    have e := ih a t ht (by rw [ep];exact hm)
    rw [ep] at e
    have ho := hv n (S n) _ (mem n a) (a n) b hx2 ha1 hb hb1
    rw [part,Finset.sum_range_succ]
    exact (dist_triangle _ ((d t p).val (part u a n)) _).trans
      ((add_le_add ho e).trans (by linarith))

omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] [SeparableSpace E] [Fact (NormStable (X := E))] in
theorem rescale (u : ℕ → E) (a : ℕ → K) (n : ℕ) (c : K) (r : ℝ) :
    part u (fun i => c*a i) n = c • part u a n ∧
    total r (fun i => c*a i) n = ‖c‖^r * total r a n := by
  simp only [part,total,Finset.smul_sum,smul_smul,norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),Finset.mul_sum,and_self]

omit [IsScalarTower ℝ K E] in
theorem estimates (h : Power K p r) {u : ℕ → E} (hu : Valid p r u K) (a : ℕ → K) (n : ℕ) :
    (total r a n)^r⁻¹ ≤ 2 * ‖part u a n‖ ∧ ‖part u a n‖ ≤ 2 * (total r a n)^r⁻¹ := by
  have hr := zero_lt_one.trans_le h.hr
  let R := (total r a n)^r⁻¹
  have hn := total_nn r a n
  have hR : 0 ≤ R := Real.rpow_nonneg hn _
  have hp : R^r = total r a n := Real.rpow_inv_rpow hn hr.ne'
  rcases hR.eq_or_lt with e|e
  · rw [← e,Real.zero_rpow hr.ne'] at hp
    have hz : part u a n = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have ht : ‖a i‖^r ≤ total r a n :=
        Finset.single_le_sum (f := fun j => ‖a j‖^r) (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) hi
      have he := (Real.rpow_eq_zero (norm_nonneg (a i)) hr.ne').mp
        (le_antisymm (ht.trans hp.ge) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [norm_eq_zero.mp he,zero_smul]
    change R ≤ _ ∧ _ ≤ 2*R
    rw [hz,norm_zero,← e];norm_num
  let c : K := (R⁻¹ : ℝ)
  have hc : ‖c‖ = R⁻¹ := by unfold c; rw [RCLike.norm_ofReal,abs_of_pos (inv_pos.mpr e)]
  obtain ⟨e1,e2⟩ := rescale u a n c r
  have et : total r (fun i => c * a i) n = 1 := by
    rw [e2,hc,Real.inv_rpow e.le,← hp,inv_mul_cancel₀ (Real.rpow_pos_of_pos e _).ne']
  have he := hu n (fun i => c*a i) 0 le_rfl (by rw [et,Real.zero_rpow hr.ne',add_zero])
  rw [dz,et,Real.zero_rpow hr.ne',add_zero,Real.one_rpow,e1] at he
  have ex (x : E) : (pt (0:E)).val x = ‖x‖ := by simp [pt,tr]
  rw [ex,norm_smul,hc,Real.dist_eq,abs_le] at he
  have h₁ : 1/2 ≤ R⁻¹ * ‖part u a n‖ := by linarith [budget_lt zero_lt_one n]
  have h₂ : R⁻¹ * ‖part u a n‖ ≤ 2 := by linarith [budget_lt zero_lt_one n]
  rw [le_inv_mul_iff₀ e] at h₁
  rw [inv_mul_le_iff₀ e] at h₂
  change R ≤ _ ∧ _ ≤ 2*R
  constructor <;> linarith
end Hanson.KM
