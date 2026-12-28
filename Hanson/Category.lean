import Hanson.Statement

/-! A separate-continuity lemma. The dense sets used to find a zero
may depend on the coordinate, operation and tolerance. -/

open Set Filter Topology TopologicalSpace

namespace Hanson

theorem small_recip {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)).exists

theorem dense_interior_diagonal {X : Type*} [MetricSpace X] [CompactSpace X]
    (H : X → X → ℝ)
    (hl : ∀ y, Continuous fun x => H x y) (hr : ∀ x, Continuous (H x))
    (h : ∀ ε : ℝ, 0 < ε → Dense {x | H x x < ε})
    {ε : ℝ} (he : 0 < ε) :
    Dense (interior {x | H x x < ε}) := by
  let S (n : ℕ) := {x : X | ∀ y z : X, dist y z < 1 / ((n : ℝ) + 1) →
    dist (H x y) (H x z) ≤ ε / 4}
  have hc : ∀ n, IsClosed (S n) := by
    intro n
    apply isClosed_of_closure_subset
    intro x hx y z hyz
    have hs : S n ⊆ {w | dist (H w y) (H w z) ≤ ε / 4} :=
      fun w hw => hw y z hyz
    exact closure_minimal hs (isClosed_le ((hl y).dist (hl z)) continuous_const) hx
  have hu : ⋃ n, S n = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    have hux := CompactSpace.uniformContinuous_of_continuous (hr x)
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff_le.mp hux (ε / 4) (by positivity)
    obtain ⟨n, hn⟩ := small_recip hδ
    exact mem_iUnion.mpr ⟨n, fun y z hyz => hd (hyz.trans hn).le⟩
  have hd := dense_iUnion_interior_of_closed hc hu
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx', hx⟩ := hd.exists_mem_open hU hne
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hx'
  obtain ⟨a, ha'', ⟨ha, ha'⟩⟩ := (h (ε / 4) (by positivity)).exists_mem_open
    (U := U ∩ interior (S n)) (hU.inter isOpen_interior) ⟨x, hx, hxn⟩
  change H a a < ε / 4 at ha''
  have hi : a ∈ interior {x | H x x < ε} := by
    rw [mem_interior_iff_mem_nhds]
    have hA : S n ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha'
    have hB : ∀ᶠ y in 𝓝 a, dist y a < 1 / ((n : ℝ) + 1) :=
      Metric.ball_mem_nhds _ (by positivity)
    have hC : ∀ᶠ y in 𝓝 a, H y a < ε / 4 :=
      (hl a).continuousAt.eventually (gt_mem_nhds ha'')
    filter_upwards [hA, hB, hC] with y hy hy' hy''
    have ht := hy y a hy'
    rw [Real.dist_eq] at ht
    change H y y < ε
    linarith [(abs_le.mp ht).2]
  exact ⟨a, ha, hi⟩

/-- A countable family of separate-continuity problems on a common compactum. -/
theorem simultaneous {X J : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [Countable J] (G : J → X → X → Value) (h : J → X → Value)
    (gl : ∀ j y, Continuous fun x => G j x y)
    (gr : ∀ j x, Continuous (G j x)) (hc : ∀ j, Continuous (h j))
    (hd : ∀ j (ε : ℝ), 0 < ε → Dense {x | dist (G j x x) (h j x) < ε}) :
    ∃ x, ∀ j, G j x x = h j x := by
  let V (i : J × ℕ) := interior {x | dist (G i.1 x x) (h i.1 x) < 1 / ((i.2 : ℝ) + 1)}
  have hV : ∀ i, Dense (V i) := by
    rintro ⟨j,n⟩
    exact dense_interior_diagonal (fun x y => dist (G j x y) (h j x))
      (fun y => (gl j y).dist (hc j)) (fun x => (gr j x).dist continuous_const)
      (hd j) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen (f := V) (fun _ => isOpen_interior) hV).nonempty
  refine ⟨x, fun j => ?_⟩
  by_contra hn
  obtain ⟨n,hn'⟩ := small_recip (dist_pos.mpr hn)
  have hs : dist (G j x x) (h j x) < 1 / ((n : ℝ) + 1) :=
    interior_subset (mem_iInter.mp hx (j,n))
  exact (lt_asymm hs hn')

end Hanson
