import Hanson.Statement

open Filter
open scoped ENNReal
namespace Hanson

theorem free_iff_nonprincipal (U : Ultrafilter ℕ) :
    Free U ↔ ∀ n, U ≠ pure n := by
  constructor
  · rintro h n rfl
    have hn : {i : ℕ | n < i} ∈ (↑(pure n : Ultrafilter ℕ) : Filter ℕ) :=
      h (eventually_gt_atTop n)
    exact (lt_irrefl n) hn
  · intro h
    rcases U.le_cofinite_or_eq_pure with hu | ⟨n, hn⟩
    · exact hu.trans_eq Nat.cofinite_eq_atTop
    · exact (h n hn).elim

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : ℕ → SeqLp 𝕜 p}

theorem UnitBlocks.independent (h : UnitBlocks u) : LinearIndependent 𝕜 u := by
  obtain ⟨hu,m,hm,hs⟩ := h
  apply linearIndependent_iff'.mpr
  intro s g hsum j hj
  have hex : ∃ k, u j k ≠ 0 := by
    by_contra! hz
    have he : u j = 0 := lp.ext (funext hz)
    have := hu j
    simp [he] at this
  obtain ⟨k,hk⟩ := hex
  obtain ⟨lo,hi⟩ := hs j k hk
  have he : (∑ i ∈ s, g i • u i) k = 0 := by rw [hsum]; rfl
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj] at he
  · exact (mul_eq_zero.mp (show g j * u j k = 0 from he)).resolve_right hk
  · intro i _ hij
    have hz : u i k = 0 := by
      by_contra hn
      obtain ⟨a,b⟩ := hs i k hn
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (not_lt_of_ge (le_trans (hm.monotone hlt) lo)) b
      · exact (not_lt_of_ge (le_trans (hm.monotone hgt) a)) hi
    change g i • u i k = 0
    rw [hz, smul_zero]

theorem UnitBlocks.infinite_span (h : UnitBlocks u) :
    ¬ FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range u)).topologicalClosure := by
  let W := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  let v : ℕ → W := fun n => ⟨u n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self n))⟩
  have hv : LinearIndependent 𝕜 v := LinearIndependent.of_comp W.subtype h.independent
  intro hf
  have : Finite ℕ := hv.finite
  exact not_finite ℕ

end Hanson
