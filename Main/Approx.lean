import Main.Mix
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]
  {C : Set (Ty E)}

def Good (a b : ℝ) (q : Ty E) (ε : ℝ) :=
  ∀ x, dist ((mix a q).val x) ((d b q).val x) ≤ ε

theorem Good.scale {a b ε : ℝ} {q : Ty E} (h : Good a b q ε) (_he : 0 ≤ ε) (r : ℝ) :
    Good a b (d r q) (|r| * ε) := by
  intro x
  rw [mix_d,d_swap b r]
  by_cases hr : r = 0
  · simp [hr]
  change dist (dr r _ x) (dr r _ x) ≤ _
  simp only [dr,ite_eq_right hr,Real.norm_eq_abs]
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_abs,← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem Good.add {a b ε η : ℝ} {p q : Ty E} (h : Good a b p ε) (k : Good a b q η) :
    Good a b (op p q) (ε+η) := by
  intro x
  rw [mix_add,dop]
  refine (dist_triangle _ ((op (d b p) (mix a q)).val x) _).trans
    (add_le_add (op_dist h _ _) ?_)
  rw [comm (d b p),comm (d b p)]
  exact op_dist k _ _

theorem taper_est (hc : Cone C) (a : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ b ∈ Icc 1 (1+|a|), ∃ p ∈ C, mass p = 1 ∧ Good a b p (η*(5*(1+|a|))) := by
  obtain ⟨b,hb,hb',q,t,hq,hm,ht,h1,h2⟩ :=
    taper_mix hc a (show 1 < 1+η by linarith) (max 1 η⁻¹)
  have hmq := lt_of_le_of_lt (le_max_left _ _) hm
  have hp := zero_lt_one.trans hmq
  have hh : 1 < mass q * η := (inv_lt_iff_one_lt_mul₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  have mt : mass t ≤ (1+|a|)*mass q + (b+b) := by
    have h := ht 0
    rw [Real.dist_eq] at h
    have e : mass t - mass (d b q) ≤ b+b := (abs_le.mp h).2
    rw [dm,Real.norm_of_nonneg (zero_le_one.trans hb)] at e
    nlinarith
  have hgood : Good a b q (η * (5*(1+|a|)) * mass q) := by
    intro x
    have aux (v : Ty E) : (d (1+η) v).val x - v.val x ≤ η * mass v := by
      have h := dlip (1+η) 1 v x
      rw [d_one,Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos he] at h
      exact (abs_le.mp h).2
    have hx := ht x
    rw [Real.dist_eq,abs_le] at hx ⊢
    have h4 := mul_le_mul_of_nonneg_left (mix_bound a q) he.le
    have h5 := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ 1+|a| by positivity)
    constructor
    · nlinarith only [aux (mix a q),hx.1,h2 x,h4,h5,hb',hb]
    · have h7 := mul_le_mul_of_nonneg_left (show mass t ≤ 3 * (1+|a|)*mass q by nlinarith [abs_nonneg a]) he.le
      nlinarith only [aux t,hx.2,h1 x,h7,h5,hb',hb]
  refine ⟨b,⟨hb,hb'⟩,un q,hc.scale _ hq,un_mass hp,?_⟩
  have h := hgood.scale (by positivity) (mass q)⁻¹
  rw [abs_of_pos (inv_pos.mpr hp),mul_comm _ (mass q),inv_mul_cancel_left₀ hp.ne'] at h
  exact h

def near (C : Set (Ty E)) (a b ε : ℝ) := {p | p ∈ C ∧ Good a b p ε}
def gamma (C : Set (Ty E)) (a b : ℝ) :=
  {p | ∀ ε : ℝ, 0 < ε → p ∈ closure (near C a b ε)}

theorem approximate (hc : Cone C) (a : ℝ) :
    ∃ b ∈ Icc 1 (1+|a|), ∃ p ∈ gamma C a b, mass p = 1 := by
  choose b hb p hp hm hg using fun n : ℕ =>
    taper_est hc a (show 0 < 1 / ((n : ℝ)+1) by positivity)
  have hk : IsCompact (Icc 1 (1+|a|) ×ˢ slice E) := isCompact_Icc.prod slice_cpt
  obtain ⟨⟨c,q⟩,⟨hc',hq⟩,f,hf,ht⟩ := hk.tendsto_subseq
    (x := fun i => (b i,p i)) (fun i => ⟨hb i,hc.sym (hp i),hm i⟩)
  refine ⟨c,hc',q,?_,hq.2⟩
  intro ε he
  have e1 : Tendsto (fun i => 1/((f i:ℝ)+1) * (5*(1+|a|))) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop).mul_const (5*(1+|a|))
  have e2 : Tendsto (fun i => dist (b (f i)) c) atTop (𝓝 0) := by
    exact tendsto_iff_dist_tendsto_zero.mp (show Tendsto (fun i => b (f i)) atTop (𝓝 c) from (continuous_fst.tendsto _).comp ht)
  apply isClosed_closure.mem_of_tendsto (show Tendsto (fun i => p (f i)) atTop (𝓝 q) from (continuous_snd.tendsto _).comp ht)
  filter_upwards [(e1.add e2).eventually (gt_mem_nhds (show 0+0 < ε by linarith))] with i hi
  refine subset_closure ⟨hp _,fun x => (dist_triangle _ ((d (b (f i)) (p (f i))).val x) _).trans ?_⟩
  have h := dlip (b (f i)) c (p (f i)) x
  rw [hm,mul_one] at h
  exact (add_le_add (hg _ _) h).trans (le_of_lt hi)
end Hanson.KM
