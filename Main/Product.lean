import Main.Types
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E]

theorem scaled_limit {c : ℝ} (hc : 0 < c) {a : ℕ → Value} {l : ℝ}
    (h : Tendsto (fun n => c * (a n).val) atTop (𝓝 l)) :
    ∃ z : Value, Tendsto a atTop (𝓝 z) ∧ c*z.val = l := by
  have ht : Tendsto (fun i => (a i).val) atTop (𝓝 (l/c)) := by
    simpa only [mul_div_cancel_left₀ _ hc.ne'] using h.div_const c
  have hm : l/c ∈ Value := isClosed_Icc.mem_of_tendsto ht
    (Eventually.of_forall fun n => (a n).property)
  exact ⟨⟨_,hm⟩,tendsto_subtype_rng.mpr ht,mul_div_cancel₀ _ hc.ne'⟩

theorem norm_matrix (h : NormStable (X := E)) {u v : ℕ → E} (hu : BddSeq u) (hv : BddSeq v)
    {r s : ℕ → ℝ}
    (hr : ∀ i, Tendsto (fun j => ‖u i + v j‖) atTop (𝓝 (r i)))
    (hs : ∀ j, Tendsto (fun i => ‖u i + v j‖) atTop (𝓝 (s j))) :
    ∃ z, Tendsto r atTop (𝓝 z) ∧ Tendsto s atTop (𝓝 z) := by
  obtain ⟨c,A,hc,hA,he⟩ := h u v hu hv
  simp only [he] at hr hs
  choose a ha ea using fun i => scaled_limit hc (a := A i) (hr i)
  choose b hb eb using fun j => scaled_limit hc (a := fun i => A i j) (hs j)
  obtain ⟨z,hz,hz'⟩ := matrix_limit hA ha hb
  refine ⟨c*z.val,?_,?_⟩
  · exact (((continuous_subtype_val.tendsto _).comp hz).const_mul c).congr'
      (Eventually.of_forall ea)
  · exact (((continuous_subtype_val.tendsto _).comp hz').const_mul c).congr'
      (Eventually.of_forall eb)

theorem mat [Fact (NormStable (X := E))] {p q : Ty E} {u v : ℕ → E}
    (hu : Tendsto (pt ∘ u) atTop (𝓝 p)) (hv : Tendsto (pt ∘ v) atTop (𝓝 q)) (x : E) :
    ∃ z, Tendsto (fun i => q.val (x+u i)) atTop (𝓝 z) ∧
      Tendsto (fun i => p.val (x+v i)) atTop (𝓝 z) := by
  have hb : BddSeq (fun i => x+u i) := by
    obtain ⟨R,h⟩ := bdd hu
    exact ⟨‖x‖+R,fun i => (norm_add_le _ _).trans (add_le_add le_rfl (h i))⟩
  refine norm_matrix Fact.out hb (bdd hv) (fun i => ((ev (x+u i)).tendsto _).comp hv) ?_
  intro j
  exact (((ev (x+v j)).tendsto _).comp hu).congr' (Eventually.of_forall fun i =>
    congrArg norm (add_right_comm x (v j) (u i)))

variable [SeparableSpace E] [Fact (NormStable (X := E))]
def raw (p q : Ty E) (x : E) :=
  (mat (rep p).choose_spec (rep q).choose_spec x).choose

theorem raw_lim {p : Ty E} {u : ℕ → E} (hu : Tendsto (pt ∘ u) atTop (𝓝 p)) (q : Ty E) (x : E) :
    Tendsto (fun i => q.val (x+u i)) atTop (𝓝 (raw p q x)) := by
  obtain ⟨z,hz,hz'⟩ := mat hu (rep q).choose_spec x
  have he : z = raw p q x := tendsto_nhds_unique hz'
    (mat (rep p).choose_spec (rep q).choose_spec x).choose_spec.2
  exact he ▸ hz

theorem raw_comm (p q : Ty E) (x : E) : raw p q x = raw q p x :=
  tendsto_nhds_unique (mat (rep p).choose_spec (rep q).choose_spec x).choose_spec.2
    (raw_lim (rep q).choose_spec p x)

def op (p q : Ty E) : Ty E := ⟨raw p q,by
  have aux (u : E) : (fun x => q.val (x+u)) ∈ closure (range tr) := by
    obtain ⟨v,hv⟩ := rep q
    refine isClosed_closure.mem_of_tendsto (f := fun i => tr (u+v i)) (b := atTop)
      (tendsto_pi_nhds.mpr ?_) (Eventually.of_forall fun i => subset_closure (mem_range_self _))
    intro x
    exact (((ev (x+u)).tendsto _).comp hv).congr' (Eventually.of_forall fun i =>
      congrArg norm (add_assoc x u (v i)))
  obtain ⟨u,hu⟩ := rep p
  exact isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.mpr (raw_lim hu q) : Tendsto (fun i x => q.val (x+u i)) atTop (𝓝 (raw p q)))
    (Eventually.of_forall fun i => aux (u i))⟩

theorem comm (p q : Ty E) : op p q = op q p := Subtype.ext (funext (raw_comm _ _))
@[simp] theorem opt (u : E) (q : Ty E) (x : E) : (op (pt u) q).val x = q.val (x+u) :=
  tendsto_nhds_unique (raw_lim (p := pt u) (u := fun _ => u) tendsto_const_nhds q x)
    tendsto_const_nhds
@[simp] theorem opp (u v : E) : op (pt u) (pt v) = pt (u+v) := by
  apply Subtype.ext
  funext x
  rw [opt]
  simp [pt,tr,add_assoc]

theorem approx_continuous {X U : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (pt : U → X) (g : U → ℝ) (f : X → ℝ)
    (hr : ∀ q, ∃ u : ℕ → U, Tendsto (pt ∘ u) atTop (𝓝 q))
    (h : ∀ q (u : ℕ → U), Tendsto (pt ∘ u) atTop (𝓝 q) →
      Tendsto (fun i => g (u i)) atTop (𝓝 (f q))) : Continuous f := by
  let : MetricSpace X := metrizableSpaceMetric X
  apply SeqContinuous.continuous
  intro x q hx
  have pick (i : ℕ) : ∃ v, dist (x i) (pt v) < 1 / ((i : ℝ) + 1) ∧
      dist (g v) (f (x i)) < 1 / ((i : ℝ) + 1) := by
    obtain ⟨u,hu⟩ := hr (x i)
    have hp : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp hu _ hp).and
      (Metric.tendsto_nhds.mp (h _ u hu) _ hp)).exists
    exact ⟨u j, (dist_comm _ _).trans_lt hj, hj'⟩
  choose u hu hv using pick
  have hs := near_limit (v := pt ∘ u) hx hu
  exact near_limit (h q u hs) hv

theorem left (q : Ty E) : Continuous fun p => op p q := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  exact approx_continuous pt (fun u => q.val (x+u)) _ rep (fun _ _ h => raw_lim h q x)

theorem right (p : Ty E) : Continuous (op p) := by
  simpa only [comm p] using (show Continuous (op p) from by
    rw [show op p = fun q => op q p from funext (comm p)]
    exact left p)

end Hanson.KM
