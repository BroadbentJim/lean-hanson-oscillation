import Hanson.Conclusion
import Hanson.Checks

open scoped ENNReal
open TopologicalSpace

namespace Hanson

/-- Oscillation stability on the sphere of a closed block span.
This is the analytic theorem for both scalar fields. -/
theorem theorem12_proved (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Theorem12 𝕜 p := by
  intro hp f huc hdl ε he
  let : SeparableSpace (SeqLp 𝕜 p) := separable_lp 𝕜 hp
  let F : Data 𝕜 (SeqLp 𝕜 p) := ⟨f,huc,hdl⟩
  obtain ⟨q,hq⟩ := F.fixed hp
  obtain ⟨u,hu,h⟩ := F.choose_blocks hp q hq he
  refine ⟨u,hu,ε/2,by positivity,half_lt_self he,?_⟩
  intro x y hx hy
  have h₁ : dist (f x) (q.val.val (0,1)) ≤ ε/4 := h x hx
  have h₂ : dist (f y) (q.val.val (0,1)) ≤ ε/4 := h y hy
  exact (dist_triangle_right (f x) (f y) (q.val.val (0,1))).trans (by linarith)

/-- Literal supremum formulation. The first block supplies a point of the sphere,
so the upper bound does not rely on a convention for the empty supremum. -/
theorem theorem12_sSup {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (f : SeqLp 𝕜 p → Value) (hc : UniformContinuous f)
    (hd : DoubleLimit f) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℕ → SeqLp 𝕜 p, UnitBlocks u ∧
      sSup {d : ℝ | ∃ x y, InBlockSphere u x ∧ InBlockSphere u y ∧
        d = |(f x).val - (f y).val|} < ε := by
  obtain ⟨u,hu,δ,_,hlt,hdist⟩ := theorem12_proved 𝕜 p hp f hc hd ε he
  have hx : InBlockSphere u (u 0) := by
    refine ⟨?_,hu.1 0⟩
    have hmem : u 0 ∈ closure (↑(Submodule.span 𝕜 (Set.range u)) : Set (SeqLp 𝕜 p)) :=
      subset_closure (Submodule.subset_span (Set.mem_range_self 0))
    rw [← Submodule.topologicalClosure_coe] at hmem
    exact hmem
  refine ⟨u,hu,lt_of_le_of_lt (csSup_le ?_ ?_) hlt⟩
  · exact ⟨_,u 0,u 0,hx,hx,rfl⟩
  · rintro d ⟨x,y,hx',hy,rfl⟩
    rw [← Real.dist_eq]
    exact hdist x y hx' hy

end Hanson
