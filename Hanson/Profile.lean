import Hanson.Limits

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson

/-- Only the hypotheses on the given function. -/
structure Data (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] where
  f : E → Value
  uc : UniformContinuous f
  dl : DoubleLimit f

abbrev Ball (E : Type*) [Norm E] := {u : E // ‖u‖ ≤ 1}
abbrev Profile (𝕜 E : Type*) := (E × 𝕜) → Value

theorem near_limit {X : Type*} [MetricSpace X] {u v : ℕ → X} {x : X}
    (h : Tendsto u atTop (𝓝 x))
    (hd : ∀ i, dist (u i) (v i) < 1 / ((i : ℝ) + 1)) :
    Tendsto v atTop (𝓝 x) :=
  tendsto_of_tendsto_of_dist h
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)

theorem displacement {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : Ball E) (x y : E) (t s : 𝕜) :
    dist (x + t • u.val) (y + s • u.val) ≤ dist x y + dist t s := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      add_sub_add_comm, ← sub_smul]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) u.property))

namespace Data

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (F : Data 𝕜 E)

def raw (u : E) : Profile 𝕜 E := fun z => F.f (z.1 + z.2 • u)
def prof (u : Ball E) := F.raw u.val
abbrev P := ↥(closure (range F.prof))
def pt (u : Ball E) : F.P := ⟨F.prof u, subset_closure (mem_range_self u)⟩

instance compactP : CompactSpace F.P :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem dense_pt : DenseRange F.pt := by
  intro q
  rw [closure_subtype]
  have h : range F.prof ⊆ Subtype.val '' range F.pt := by
    rintro _ ⟨u,rfl⟩
    exact ⟨F.pt u, mem_range_self u, rfl⟩
  exact closure_mono h q.property

theorem extendP {p : F.P → Prop} (hc : IsClosed {x | p x})
    (h : ∀ u, p (F.pt u)) (x : F.P) : p x := by
  exact closure_minimal (s := range F.pt)
    (by rintro _ ⟨u,rfl⟩; exact h u) hc (F.dense_pt x)

theorem eval_cont (z : E × 𝕜) : Continuous fun q : F.P => q.val z :=
  (continuous_apply z).comp continuous_subtype_val

theorem at_zero (q : F.P) (x : E) : q.val (x,0) = F.f x := by
  refine F.extendP (p := fun s => s.val (x,0) = F.f x)
    (isClosed_eq (F.eval_cont _) continuous_const) ?_ q
  intro u
  simp [pt, prof, raw]

theorem modulus (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : F.P) (x y : E) (t s : 𝕜),
      dist x y + dist t s ≤ δ → dist (q.val (x,t)) (q.val (y,s)) ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff_le.mp F.uc ε he
  refine ⟨δ,hδ,?_⟩
  intro q x y t s hs
  refine F.extendP (p := fun r => dist (r.val (x,t)) (r.val (y,s)) ≤ ε)
    (isClosed_le ((F.eval_cont _).dist (F.eval_cont _)) continuous_const) ?_ q
  exact fun u => h ((displacement u x y t s).trans hs)

theorem continuous_val (q : F.P) : Continuous q.val := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff_le]
  intro ε he
  obtain ⟨δ,hδ,h⟩ := F.modulus ε he
  refine ⟨δ / 2, by positivity, ?_⟩
  rintro ⟨x,t⟩ ⟨y,s⟩ hdist
  apply h q x y t s
  rw [Prod.dist_eq] at hdist
  exact (add_le_add (le_max_left _ _) (le_max_right _ _)).trans
    ((add_le_add hdist hdist).trans (by linarith))

variable [SeparableSpace E]

instance metrizableP : MetrizableSpace F.P := by
  obtain ⟨s,hs,hd⟩ := exists_countable_dense (E × 𝕜)
  let : Countable ↥s := hs.to_subtype
  let res (q : F.P) (z : s) := q.val z.val
  have hcont : Continuous res := continuous_pi fun z => F.eval_cont z.val
  have hinj : Function.Injective res := by
    intro q r h
    apply Subtype.ext
    funext z
    exact hd.induction (P := fun z => q.val z = r.val z)
      (fun w hw => congrFun h ⟨w,hw⟩)
      (isClosed_eq (F.continuous_val q) (F.continuous_val r)) z
  exact (hcont.isClosedEmbedding hinj).isEmbedding.metrizableSpace

theorem has_rep (q : F.P) :
    ∃ u : ℕ → Ball E, Tendsto (fun i => F.pt (u i)) atTop (𝓝 q) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp (F.dense_pt q)
  have hp : ∀ i, ∃ u, F.pt u = v i := hv
  choose u hu using hp
  exact ⟨u, by simpa only [hu] using h⟩

def rep (q : F.P) := (F.has_rep q).choose

theorem rep_lim (q : F.P) : Tendsto (fun i => F.pt (F.rep q i)) atTop (𝓝 q) :=
  (F.has_rep q).choose_spec

omit [SeparableSpace E] in
theorem rep_eval {u : ℕ → Ball E} {q : F.P}
    (hu : Tendsto (fun i => F.pt (u i)) atTop (𝓝 q)) (x : E) (t : 𝕜) :
    Tendsto (fun i => F.f (x + t • (u i).val)) atTop (𝓝 (q.val (x,t))) :=
  ((F.eval_cont (x,t)).tendsto q).comp hu

end Data
end Hanson
