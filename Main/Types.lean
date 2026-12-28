import Main.Bridge
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E]

def tr (u x : E) := ‖x + u‖
abbrev Ty (E : Type*) [NormedAddCommGroup E] := ↥(closure (range (tr (E := E))))
def pt (u : E) : Ty E := ⟨tr u,subset_closure (mem_range_self u)⟩
def mass (q : Ty E) := q.val 0
theorem ev (x : E) : Continuous fun q : Ty E => q.val x :=
  (continuous_apply x).comp continuous_subtype_val
theorem mc : Continuous (mass (E := E)) := ev 0

theorem dense : DenseRange (pt (E := E)) := by
  intro q
  rw [closure_subtype]
  exact closure_mono (by rintro _ ⟨u,rfl⟩; exact ⟨pt u,mem_range_self u,rfl⟩) q.property

theorem extend {P : Ty E → Prop} (hc : IsClosed {q | P q}) (h : ∀ u, P (pt u)) (q : Ty E) :
    P q := Dense.induction dense (P := P) (by rintro _ ⟨u,rfl⟩; exact h u) hc q

@[simp] theorem mp (u : E) : mass (pt u) = ‖u‖ := by simp [mass,pt,tr]
theorem nn (q : Ty E) (x : E) : 0 ≤ q.val x :=
  extend (P := fun p => 0 ≤ p.val x) (isClosed_le continuous_const (ev x)) (fun _ => norm_nonneg _) q
theorem lip (q : Ty E) (x y : E) : dist (q.val x) (q.val y) ≤ dist x y := by
  refine extend (P := fun p => dist (p.val x) (p.val y) ≤ dist x y)
    (isClosed_le ((ev x).dist (ev y)) continuous_const) ?_ q
  intro u
  exact (dist_norm_norm_le (x+u) (y+u)).trans (by rw [← dist_eq_norm,dist_add_right])

theorem cv (q : Ty E) : Continuous q.val :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using lip q x y).continuous

theorem upper (q : Ty E) (x : E) : q.val x ≤ ‖x‖ + mass q := by
  have h := lip q x 0
  rw [Real.dist_eq,dist_zero_right] at h
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

theorem compact_mass (R : ℝ) : IsCompact {q : Ty E | mass q ≤ R} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have hc := (isCompact_pi_infinite (s := fun x : E => Icc 0 (‖x‖ + R))
    (fun _ => isCompact_Icc))
  apply hc.of_isClosed_subset
  · exact isClosed_closure.isClosedMap_subtype_val _
      (isClosed_le mc continuous_const)
  · rintro _ ⟨q,hq,rfl⟩ x
    exact ⟨nn q x,(upper q x).trans (add_le_add le_rfl hq)⟩

variable [SeparableSpace E]

instance metr : MetrizableSpace (Ty E) := by
  let d := denseSeq E
  let r (q : Ty E) (n : ℕ) := q.val (d n)
  have hc : Continuous r := continuous_pi fun n => ev _
  have hi : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    funext z
    exact Dense.induction (denseRange_denseSeq E) (P := fun w => x.val w = y.val w)
      (by rintro _ ⟨n,rfl⟩; exact congrFun h n) (isClosed_eq (cv x) (cv y)) z
  have hind : IsInducing r := by
    rw [isInducing_iff_nhds]
    intro q
    refine le_antisymm (tendsto_iff_comap.mp (hc.tendsto q)) ?_
    let l := comap r (𝓝 (r q))
    change Tendsto id l (𝓝 q)
    apply IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (ε/3) (by positivity)
    have h : Tendsto r l (𝓝 (r q)) := tendsto_comap
    filter_upwards [Metric.tendsto_nhds.mp (((continuous_apply n).tendsto _).comp h) _
      (by positivity : 0 < ε/3)] with p hp
    change dist (p.val x) (q.val x) < ε
    change dist (p.val (d n)) (q.val (d n)) < ε/3 at hp
    change dist x (d n) < ε/3 at hn
    linarith [lip p x (d n), lip q x (d n),
      dist_triangle (p.val x) (p.val (d n)) (q.val (d n)),
      dist_triangle_right (p.val x) (q.val x) (q.val (d n))]
  exact (show IsEmbedding r from ⟨hind,hi⟩).metrizableSpace

theorem rep (q : Ty E) : ∃ u : ℕ → E, Tendsto (pt ∘ u) atTop (𝓝 q) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp (dense q)
  choose u hu using show ∀ i, ∃ u, pt u = v i from hv
  exact ⟨u,by simpa only [Function.comp_def,hu] using h⟩

omit [SeparableSpace E] in
theorem bdd {q : Ty E} {u : ℕ → E} (h : Tendsto (pt ∘ u) atTop (𝓝 q)) : BddSeq u := by
  obtain ⟨R,hR⟩ := ((mc.tendsto _).comp h).bddAbove_range
  exact ⟨R,fun i => by simpa using hR (mem_range_self i)⟩

end Hanson.KM
