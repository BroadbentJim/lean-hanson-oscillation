import Hanson.Selection

open Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section

namespace Hanson.Data

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [SeparableSpace (SeqLp 𝕜 p)] (F : Data 𝕜 (SeqLp 𝕜 p))

/-- The final closure uses approximants of norm at most two. No
normalisation or selection of a basis of the closed span is needed. -/
theorem choose_blocks (hp : p ≠ ⊤) (q : F.K) (hq : F.FixedAt q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℕ → SeqLp 𝕜 p, UnitBlocks u ∧
      ∀ x, InBlockSphere u x → dist (F.f x) (q.val.val (0,1)) ≤ ε / 4 := by
  choose v nextStage h using F.grow hp q hq he
  let state : ∀ n, F.Stage q ε n :=
    Nat.rec (motive := fun n => F.Stage q ε n) (F.initial hp q ε) nextStage
  let u (n : ℕ) := v n (state n)
  let Y (n : ℕ) := Submodule.span 𝕜 (state n).gens
  have step (n : ℕ) :
      (state n).cut < (state (n+1)).cut ∧ ‖u n‖ = 1 ∧
      After (state n).cut (u n) ∧ Before (state (n+1)).cut (u n) ∧
      (state n).gens ⊆ (state (n+1)).gens ∧ u n ∈ (state (n+1)).gens :=
    h n (state n)
  have mono : Monotone Y :=
    monotone_nat_of_le_succ fun n => Submodule.span_mono (step n).2.2.2.2.1
  have blocks : UnitBlocks u := by
    refine ⟨fun n => (step n).2.1, fun n => (state n).cut,
      strictMono_nat_of_lt_succ (fun n => (step n).1), ?_⟩
    intro j i hi
    exact ⟨le_of_not_gt fun hlt => hi ((step j).2.2.1 i hlt),
      lt_of_not_ge fun hle => hi ((step j).2.2.2.1 i hle)⟩
  have capture (x : SeqLp 𝕜 p) (hx : x ∈ Submodule.span 𝕜 (range u)) :
      ∃ n, x ∈ Y n := by
    refine Submodule.span_induction (p := fun z _ => ∃ n, z ∈ Y n)
      ?_ ⟨0, (Y 0).zero_mem⟩ ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      exact ⟨j+1,Submodule.subset_span (step j).2.2.2.2.2⟩
    · rintro x y _ _ ⟨n,hn⟩ ⟨m,hm⟩
      exact ⟨max n m,(Y _).add_mem (mono (le_max_left n m) hn) (mono (le_max_right n m) hm)⟩
    · rintro a x _ ⟨n,hn⟩
      exact ⟨n,(Y n).smul_mem a hn⟩
  have hr := positive_exp hp
  have bound (x : SeqLp 𝕜 p) (hx : x ∈ Submodule.span 𝕜 (range u)) (hn : ‖x‖ ≤ 2) :
      dist (F.f x) (q.val.val (0,(‖x‖ : 𝕜))) ≤ ε/4 := by
    obtain ⟨n,hx'⟩ := capture x hx
    have ht := (state n).control x hx' 0 le_rfl (by
      rw [Real.zero_rpow hr.ne', add_zero]
      exact Real.rpow_le_rpow (norm_nonneg x) hn hr.le)
    rw [RCLike.ofReal_zero, F.at_zero, radius_right hr (norm_nonneg _)] at ht
    exact ht.trans (budget_lt he n).le
  refine ⟨u,blocks,?_⟩
  rintro x ⟨hx,hx1⟩
  have hcl : x ∈ closure (↑(Submodule.span 𝕜 (range u)) : Set (SeqLp 𝕜 p)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hx
  obtain ⟨y,hy,hxy⟩ := mem_closure_iff_seq_limit.mp hcl
  have hc : Continuous fun z : SeqLp 𝕜 p => q.val.val (0,(‖z‖ : 𝕜)) := by
    have hg : Continuous (fun z : SeqLp 𝕜 p => ((0 : SeqLp 𝕜 p), (‖z‖ : 𝕜))) :=
      continuous_const.prodMk (RCLike.continuous_ofReal.comp continuous_norm)
    exact (F.continuous_val q.val).comp hg
  have ht := ((F.uc.continuous.tendsto x).comp hxy).dist ((hc.tendsto x).comp hxy)
  have hn : ∀ᶠ i in atTop, ‖y i‖ < 2 :=
    hxy.norm.eventually (gt_mem_nhds (by rw [hx1]; norm_num))
  have hb : dist (F.f x) (q.val.val (0,(‖x‖ : 𝕜))) ≤ ε/4 :=
    le_of_tendsto ht (hn.mono fun i hi => bound (y i) (hy i) hi.le)
  rwa [hx1, RCLike.ofReal_one] at hb

end Hanson.Data
