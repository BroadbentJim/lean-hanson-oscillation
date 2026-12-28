import Main.Law
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E]

theorem noTriangle (h : NormStable (X := E)) (x y : ℕ → E) (hx : BddSeq x) (hy : BddSeq y)
    (hi : ∀ i j, i < j → 3/2 < ‖x i + y j‖)
    (lo : ∀ i j, j < i → ‖x i + y j‖ < 5/4) : False := by
  obtain ⟨c,A,_,hc,he⟩ := h x y hx hy
  let W := Filter.hyperfilter ℕ
  have hw : Free W := Nat.hyperfilter_le_atTop
  have lim (f : ℕ → Value) : Tendsto (fun i => c*(f i).val) (W : Filter ℕ)
      (𝓝 (c*(uLim W f).val)) :=
    ((continuous_subtype_val.tendsto _).comp (tendsto_uLim W f)).const_mul c
  have h1 : 3/2 ≤ c*(uLim W (fun i => uLim W (A i))).val := by
    apply ge_of_tendsto (lim _)
    apply Eventually.of_forall
    intro i
    apply ge_of_tendsto (lim _)
    exact (eventually_gt_atTop i).filter_mono hw |>.mono fun j hj =>
      (hi i j hj).le.trans_eq (he i j)
  have h2 : c*(uLim W (fun j => uLim W (fun i => A i j))).val ≤ 5/4 := by
    apply le_of_tendsto (lim _)
    apply Eventually.of_forall
    intro j
    apply le_of_tendsto (lim _)
    exact (eventually_gt_atTop j).filter_mono hw |>.mono fun i hi =>
      (he i j).ge.trans (lo i j hi).le
  rw [hc W W hw hw] at h1
  linarith

variable [NormedSpace ℝ E] [SeparableSpace E] [Fact (NormStable (X := E))]
  {p : Ty E}

omit [SeparableSpace E] [Fact (NormStable (X := E))] in
theorem large (h : Sym p) (x : E) : ‖x‖ ≤ p.val x := by
  simpa only [dz,pt,tr,add_zero] using small h (a := 0) (by norm_num) x

omit [SeparableSpace E] [Fact (NormStable (X := E))] in
theorem geMass (h : Sym p) (x : E) : mass p ≤ p.val x := by
  have ee : p.val (-x) = p.val x := by
    have ht := congrArg (fun q : Ty E => q.val x) (show d (-1:ℝ) p = p from h)
    change dr (-1:ℝ) p x = p.val x at ht
    simpa [dr] using ht
  suffices 2 * mass p ≤ p.val x + p.val (-x) by linarith
  refine extend (P := fun q => 2*mass q ≤ q.val x + q.val (-x))
    (isClosed_le (continuous_const.mul mc) ((ev x).add (ev (-x)))) ?_ p
  intro u
  rw [mp]
  change 2*‖u‖ ≤ ‖x+u‖+‖-x+u‖
  have e := norm_add_le (x+u) (-x+u)
  rw [show x+u+(-x+u) = (2:ℝ) • u by rw [two_smul];abel,
    norm_smul,Real.norm_of_nonneg (by norm_num)] at e
  exact e

structure Stage (p : Ty E) where
  z : E
  X : Finset E
  Y : Finset E
  hz : p.val z < 5/4
  row : ∀ x ∈ X, 3/2 < ‖x+z‖
  col : ∀ y ∈ Y, p.val y < 5/4

theorem noIdem (h : Ray p) (hi : op p p = p) : False := by
  classical
  obtain ⟨u,hu⟩ := rep p
  have evu (x : E) : Tendsto (fun i => ‖x+u i‖) atTop (𝓝 (p.val x)) :=
    ((ev x).tendsto _).comp hu
  have step (s : Stage p) : ∃ x : E, ∃ t : Stage p, ‖x‖ ≤ 2 ∧ x ∈ t.X ∧ s.z ∈ t.Y ∧
      s.X ⊆ t.X ∧ s.Y ⊆ t.Y ∧ ∀ y ∈ s.Y, ‖x+y‖ < 5/4 := by
    have h1 : ∀ᶠ i in atTop, p.val (s.z+u i) < 5/4 := by
      exact (raw_lim hu p s.z).eventually (gt_mem_nhds (show (op p p).val s.z < 5/4 by rw [hi]; exact s.hz))
    have h2 : ∀ᶠ i in atTop, ∀ x ∈ s.X, 3/2 < ‖x+(s.z+u i)‖ := by
      apply (eventually_all_finset _).mpr
      intro x hx
      simp only [← add_assoc]
      exact (evu _).eventually (lt_mem_nhds ((s.row _ hx).trans_le (large h.sym _)))
    have h3 : ∀ᶠ i in atTop, ∀ y ∈ s.Y, ‖u i+y‖ < 5/4 := by
      apply (eventually_all_finset _).mpr
      intro y hy
      simpa only [add_comm y] using (evu y).eventually (gt_mem_nhds (s.col _ hy))
    have h4 : ∀ᶠ i in atTop, 3/2 < ‖u i+(s.z+u i)‖ := by
      have he : 3/2 < (d (2:ℝ) p).val s.z := by
        apply lt_of_lt_of_le _ (geMass (h.sym.scale _) _)
        rw [dm,h.unit];norm_num
      have ht : Tendsto (fun i => ‖s.z + (2:ℝ) • u i‖) atTop (𝓝 ((d (2:ℝ) p).val s.z)) := by
        have hv := (((ev s.z).comp (dc (2:ℝ))).tendsto _).comp hu
        simp only [Function.comp_def,dp] at hv
        exact hv
      filter_upwards [ht.eventually (lt_mem_nhds he)] with i hi'
      rwa [show u i+(s.z+u i) = s.z+(2:ℝ) • u i by rw [two_smul];abel]
    have h5 : ∀ᶠ i in atTop, ‖u i‖ < 2 := by
      have ht : Tendsto (fun i => ‖u i‖) atTop (𝓝 1) := by
        simpa only [Function.comp_def,mp,h.unit] using (mc.tendsto _).comp hu
      exact ht.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨i,e1,e2,e3,e4,e5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
    refine ⟨u i,⟨s.z+u i,insert (u i) s.X,insert s.z s.Y,e1,?_,?_⟩,
      e5.le,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _,
      Finset.subset_insert _ _,Finset.subset_insert _ _,e3⟩
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl|hz
      · exact e4
      · exact e2 z hz
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl|hz
      · exact s.hz
      · exact s.col z hz
  choose x t ht using step
  let s : ℕ → Stage p := Nat.rec ⟨0,∅,∅,by change mass p < _;rw [h.unit];norm_num,
    by simp,by simp⟩ (fun _ => t)
  have mx : Monotone (fun i => (s i).X) := monotone_nat_of_le_succ fun i => (ht (s i)).2.2.2.1
  have my : Monotone (fun i => (s i).Y) := monotone_nat_of_le_succ fun i => (ht (s i)).2.2.2.2.1
  apply noTriangle Fact.out (x ∘ s) (fun i => (s i).z)
    ⟨2,fun i => (ht _).1⟩ ⟨5/4,fun i => (large h.sym _).trans (s i).hz.le⟩
  · intro i j hij
    exact (s j).row _ ((mx (show i+1 ≤ j from hij)) (ht (s i)).2.1)
  · intro i j hji
    exact (ht (s i)).2.2.2.2.2 _ ((my (show j+1 ≤ i from hji)) (ht (s j)).2.2.1)
end Hanson.KM
