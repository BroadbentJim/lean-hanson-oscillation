import Hanson.Statement

open Filter Topology
namespace Hanson

section Matrix

theorem tendsto_uLim (U : Ultrafilter ℕ) (f : ℕ → Value) :
    Tendsto f (U : Filter ℕ) (𝓝 (uLim U f)) := by
  have h := Ultrafilter.le_nhds_lim (Ultrafilter.map f U)
  rw [Ultrafilter.coe_map] at h
  exact h

theorem uLim_eq_of_tendsto {f : ℕ → Value} {x : Value}
    (h : Tendsto f atTop (𝓝 x)) {U : Ultrafilter ℕ} (hU : Free U) :
    uLim U f = x :=
  tendsto_nhds_unique (tendsto_uLim U f) (h.mono_left hU)

theorem tendsto_of_uLim {f : ℕ → Value} {x : Value}
    (h : ∀ U : Ultrafilter ℕ, Free U → uLim U f = x) :
    Tendsto f atTop (𝓝 x) := by
  rw [Filter.tendsto_iff_comap, Filter.le_iff_ultrafilter]
  intro U hU
  apply Filter.tendsto_iff_comap.mp
  rw [← h U hU]
  exact tendsto_uLim U f

/-- The only use of the two-ultrafilter hypothesis after establishing the
elementary limit bridge. Neither product filters nor product ultrafilters occur. -/
theorem matrix_limit {A : ℕ → ℕ → Value} (hc : Commutes A)
    {r c : ℕ → Value}
    (hr : ∀ i, Tendsto (A i) atTop (𝓝 (r i)))
    (hcol : ∀ j, Tendsto (fun i => A i j) atTop (𝓝 (c j))) :
    ∃ z : Value, Tendsto r atTop (𝓝 z) ∧ Tendsto c atTop (𝓝 z) := by
  have h : ∀ U V : Ultrafilter ℕ, Free U → Free V → uLim U r = uLim V c := by
    intro U V hU hV
    have er : (fun i => uLim V (A i)) = r :=
      funext fun i => uLim_eq_of_tendsto (hr i) hV
    have ec : (fun j => uLim U (fun i => A i j)) = c :=
      funext fun j => uLim_eq_of_tendsto (hcol j) hU
    have e := hc U V hU hV
    rw [er, ec] at e
    exact e
  let W := Filter.hyperfilter ℕ
  have hW : Free W := Nat.hyperfilter_le_atTop
  refine ⟨uLim W c, tendsto_of_uLim (fun U hU => h U W hU hW), ?_⟩
  apply tendsto_of_uLim
  intro V hV
  exact (h W V hW hV).symm.trans (h W W hW hW)

end Matrix

end Hanson
