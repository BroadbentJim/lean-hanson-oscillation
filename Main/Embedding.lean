import Main.Series
open Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Hanson.KM
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  {r : ℝ}

theorem tail_eq (u : ℕ → E) (a : ℕ → K) {m n : ℕ} (hm : m ≤ n) (hr : 0 < r) :
    let b := fun i => if m ≤ i then a i else 0
    part u b n = part u a n - part u a m ∧ total r b n = total r a n - total r a m := by
  dsimp only [part,total]
  rw [Finset.sum_range_sub_sum_range hm,Finset.sum_range_sub_sum_range hm,
    Finset.sum_filter,Finset.sum_filter]
  constructor <;> apply Finset.sum_congr rfl <;> intro i hi <;> split_ifs <;>
    simp [Real.zero_rpow hr.ne']

variable [CompleteSpace E]

theorem embedding {P : ℝ≥0∞} [Fact (1 ≤ P)] (hf : P ≠ ⊤) (u : ℕ → E)
    (hu : ∀ (a : ℕ → K) (n : ℕ),
      (total P.toReal a n)^P.toReal⁻¹ ≤ 2*‖part u a n‖ ∧
      ‖part u a n‖ ≤ 2*(total P.toReal a n)^P.toReal⁻¹) :
    ∃ J : SeqLp K P →L[K] E, ∀ x, ‖x‖ ≤ ‖J x‖ := by
  have hr := positive_exp hf
  have ht (x : SeqLp K P) : Tendsto (total P.toReal x) atTop (𝓝 (‖x‖^P.toReal)) :=
    (lp.hasSum_norm hr x).tendsto_sum_nat
  have hc (x : SeqLp K P) : CauchySeq (part u x) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp (ht x).cauchySeq
      ((ε/2)^P.toReal) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    let b (i : ℕ) := if N ≤ i then x i else 0
    obtain ⟨e1,e2⟩ := tail_eq u x hn hr
    rw [dist_eq_norm,← e1]
    apply lt_of_le_of_lt (hu b n).2
    have hl : total P.toReal b n < (ε/2)^P.toReal := by
      have hs := hN n hn
      rw [Real.dist_eq] at hs
      exact e2.trans_lt (abs_lt.mp hs).2
    have e := Real.rpow_lt_rpow (total_nn _ b n) hl (inv_pos.mpr hr)
    rw [Real.rpow_rpow_inv (by positivity) hr.ne'] at e
    linarith
  choose f h using fun x => cauchySeq_tendsto_of_complete (hc x)
  let T : SeqLp K P →ₗ[K] E :=
    { toFun := f
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (h (x+y))
        refine ((h x).add (h y)).congr' (Eventually.of_forall fun n => ?_)
        simp [part,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        apply tendsto_nhds_unique (h (a • x))
        refine ((h x).const_smul a).congr' (Eventually.of_forall fun n => ?_)
        simp [part,lp.coeFn_smul,Finset.smul_sum,smul_smul] }
  have lim (x : SeqLp K P) : Tendsto (fun n => total P.toReal x n ^ P.toReal⁻¹) atTop (𝓝 ‖x‖) := by
    have e := (ht x).rpow_const (p := P.toReal⁻¹) (Or.inr (by positivity))
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hr.ne'] at e
  have hb (x : SeqLp K P) : ‖T x‖ ≤ 2 * ‖x‖ :=
    le_of_tendsto_of_tendsto (h x).norm ((lim x).const_mul 2)
      (Eventually.of_forall fun n => (hu x n).2)
  refine ⟨(2:K) • T.mkContinuous 2 hb,fun x => ?_⟩
  change ‖x‖ ≤ ‖(2:K) • f x‖
  rw [norm_smul,RCLike.norm_two]
  exact le_of_tendsto_of_tendsto (lim x) ((h x).norm.const_mul 2)
    (Eventually.of_forall fun n => (hu x n).1)

variable [NormedSpace ℝ E] [IsScalarTower ℝ K E] [SeparableSpace E]

theorem separableKM (hi : ¬ FiniteDimensional K E) (hs : NormStable (X := E)) :
    ContainsLp (⊤ : Submodule K E) := by
  have : Fact (NormStable (X := E)) := ⟨hs⟩
  obtain ⟨p,r,h⟩ := power_exists hi
  obtain ⟨u,hu⟩ := build h
  have hP : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr h.hr⟩
  have he := ENNReal.toReal_ofReal (zero_le_one.trans h.hr)
  obtain ⟨J,hJ⟩ := embedding (K := K) (P := ENNReal.ofReal r) ENNReal.ofReal_ne_top u
    (by rw [he]; exact estimates h hu)
  exact ⟨_,hP,ENNReal.ofReal_ne_top,J,fun _ => Submodule.mem_top,hJ⟩
end Hanson.KM
