import Main.Embedding
open Set TopologicalSpace
noncomputable section
namespace Hanson
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]

theorem NormStable.subspace (h : NormStable (X := E)) (Y : Submodule K E) :
    NormStable (X := Y) := by
  intro x y hx hy
  exact h (Y.subtypeL ∘ x) (Y.subtypeL ∘ y) (hx.mapL _) (hy.mapL _)

theorem separable_subspace (hi : ¬ FiniteDimensional K E) :
    ∃ Y : Submodule K E, IsClosed (Y : Set E) ∧ SeparableSpace Y ∧ ¬ FiniteDimensional K Y := by
  let I := Module.Free.ChooseBasisIndex K E
  let b := Module.Free.chooseBasis K E
  have : Infinite I := not_finite_iff_infinite.mp fun h => hi (Module.Finite.of_basis b)
  let u := b ∘ Infinite.natEmbedding I
  have hu : LinearIndependent K u := b.linearIndependent.comp _ (Infinite.natEmbedding I).injective
  let Y := (Submodule.span K (range u)).topologicalClosure
  refine ⟨Y,Submodule.isClosed_topologicalClosure _,?_,?_⟩
  · have he : IsSeparable (Y : Set E) := by
      unfold Y
      rw [Submodule.topologicalClosure_coe]
      exact ((countable_range u).isSeparable.span (R := K)).closure
    exact he.separableSpace
  · let v : ℕ → Y := fun n => ⟨u n, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self n))⟩
    have hv : LinearIndependent K v := LinearIndependent.of_comp Y.subtype hu
    intro hf
    have : Finite ℕ := hv.finite
    exact not_finite ℕ

variable [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ K E]

theorem krivine_maurey (hs : NormStable (X := E)) (hi : ¬ FiniteDimensional K E) :
    ContainsLp (⊤ : Submodule K E) := by
  obtain ⟨Y,hY,hsep,hy⟩ := separable_subspace hi
  have : CompleteSpace Y := hY.completeSpace_coe
  obtain ⟨p,hp,hf,J,_,hb⟩ := KM.separableKM hy (hs.subspace Y)
  exact ⟨p,hp,hf,Y.subtypeL.comp J,fun _ => Submodule.mem_top,hb⟩

theorem hereditary (hs : NormStable (X := E)) (Y : Submodule K E)
    (hY : IsClosed (Y : Set E)) (hi : ¬ FiniteDimensional K Y) : ContainsLp Y := by
  have : CompleteSpace Y := hY.completeSpace_coe
  obtain ⟨p,hp,hf,J,_,hb⟩ := krivine_maurey (hs.subspace Y) hi
  exact ⟨p,hp,hf,Y.subtypeL.comp J,fun x => (J x).property,hb⟩

theorem proposition62 (hs : NormStable (X := E)) (g : Ball E → Value)
    (hc : UniformContinuous g) (hd : DoubleLimit (g ∘ retract)) : OscStable K g :=
  transfer g hc hd (hereditary hs)

end Hanson
