import Main.Approx
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]
  {C : Set (Ty E)}

theorem gamma_full (hc : MinimalCone C) (a : ℝ) :
    ∃ b ∈ Icc 1 (1+|a|), C ⊆ gamma C a b := by
  obtain ⟨b,hb,p,hp,hm⟩ := approximate hc.1 a
  have sub : gamma C a b ⊆ C := fun q h =>
    closure_minimal (s := near C a b 1) (fun _ h => h.1) hc.1.closed (h 1 zero_lt_one)
  refine ⟨b,hb,hc.2 _ sub ⟨?_,⟨p,hp,hm⟩,fun h => hc.1.sym (sub h),?_,?_⟩⟩
  · apply isClosed_of_closure_subset
    intro q h ε he
    exact closure_minimal (s := gamma C a b) (fun _ k => k ε he) isClosed_closure h
  · intro r q h ε he
    let δ := ε / (|r|+1)
    have hδ : 0 < δ := by unfold δ; positivity
    have hr : |r| * δ ≤ ε := by
      have hv : δ * (|r|+1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    refine closure_minimal (s := near C a b δ) (t := d r ⁻¹' closure (near C a b ε))
      ?_ (isClosed_closure.preimage (dc r)) (h _ hδ)
    rintro t ⟨ht,ht'⟩
    exact subset_closure ⟨hc.1.scale r ht,fun x => (ht'.scale hδ.le r x).trans hr⟩
  · intro q t h k ε he
    refine closure_minimal (s := near C a b (ε/2))
      (t := (fun s => op s t) ⁻¹' closure (near C a b ε))
      ?_ (isClosed_closure.preimage (left t)) (h _ (half_pos he))
    rintro y ⟨hy,hy'⟩
    refine closure_minimal (s := near C a b (ε/2)) (t := op y ⁻¹' closure (near C a b ε))
      ?_ (isClosed_closure.preimage (right y)) (k _ (half_pos he))
    rintro z ⟨hz,hz'⟩
    exact subset_closure ⟨hc.1.add hy hz,fun x => (hy'.add hz' x).trans (by linarith)⟩

def U (C : Set (Ty E)) := {p | p ∈ C ∧ mass p = 1}

theorem dense_good {a b : ℝ} (hc : Cone C) (h : C ⊆ gamma C a b) (x : E) {ε : ℝ}
    (he : 0 < ε) :
    Dense {p : U C | dist ((mix a p.val).val x) ((d b p.val).val x) < ε} := by
  intro p
  rw [closure_subtype]
  change p.val ∈ closure _
  let D := {q : Ty E | q ∈ near C a b (ε/3) ∧ 1/2 < mass q}
  have hp : p.val ∈ closure D := by
    have hn : {q : Ty E | 1/2 < mass q} ∈ 𝓝 p.val :=
      (mc.tendsto _).eventually (lt_mem_nhds (by rw [p.property.2];norm_num))
    exact mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp
      (h p.property.1 (ε/3) (by positivity))).and_eventually (eventually_mem_set.mpr hn))
  have huc : ContinuousAt un p.val := by
    exact d_joint.continuousAt.comp
      ((mc.continuousAt.inv₀ (by rw [p.property.2]; norm_num)).prodMk_nhds continuousAt_id)
  have heq : un p.val = p.val := by rw [un,p.property.2,inv_one,d_one]
  have hm : un p.val ∈ closure (un '' D) := mem_closure_iff_frequently.mpr
    (huc.tendsto.frequently ((mem_closure_iff_frequently.mp hp).mono fun q hq => mem_image_of_mem _ hq))
  rw [heq] at hm
  refine closure_mono ?_ hm
  rintro _ ⟨q,⟨⟨hq,hg⟩,hpos⟩,rfl⟩
  have hq0 : 0 < mass q := by linarith
  refine ⟨⟨un q,hc.scale _ hq,un_mass hq0⟩,?_,rfl⟩
  refine lt_of_le_of_lt (hg.scale (by positivity) (mass q)⁻¹ x) ?_
  rw [abs_of_pos (inv_pos.mpr hq0),inv_mul_lt_iff₀ hq0]
  nlinarith

theorem eigen (hc : MinimalCone C) :
    ∃ p ∈ C, mass p = 1 ∧ ∀ a : ℝ, mix a p = d (mass (mix a p)) p := by
  choose b hb hg using gamma_full hc
  have hk : IsCompact (U C) := (compact_mass 1).of_isClosed_subset
    (hc.1.closed.inter (isClosed_eq mc continuous_const)) (fun _ h => h.2.le)
  have : CompactSpace ↥(U C) := isCompact_iff_compactSpace.mp hk
  have : Nonempty ↥(U C) := by obtain ⟨p,hp,e⟩ := hc.1.unit; exact ⟨⟨p,hp,e⟩⟩
  let : MetricSpace ↥(U C) := metrizableSpaceMetric _
  let A := denseSeq ℝ
  let X := denseSeq E
  let H (i j : ℕ) (p q : U C) :=
    dist ((op p.val (d (A i) q.val)).val (X j)) ((d (b (A i)) p.val).val (X j))
  let V (k : (ℕ × ℕ) × ℕ) := interior {p | H k.1.1 k.1.2 p p < 1/((k.2:ℝ)+1)}
  have hv (k) : Dense (V k) := by
    obtain ⟨⟨i,j⟩,n⟩ := k
    exact dense_interior_diagonal (H i j)
      (fun q => (((ev _).comp (left _)).comp continuous_subtype_val).dist
        (((ev _).comp (dc _)).comp continuous_subtype_val))
      (fun p => (((ev _).comp (right _)).comp ((dc _).comp continuous_subtype_val)).dist
        continuous_const)
      (fun ε he => dense_good hc.1 (hg (A i)) (X j) he)
      (by positivity : (0:ℝ) < 1/((n:ℝ)+1))
  obtain ⟨q,hq⟩ := (dense_iInter_of_isOpen (f := V) (fun _ => isOpen_interior) hv).nonempty
  have eq (i : ℕ) : mix (A i) q.val = d (b (A i)) q.val := by
    apply Subtype.ext
    funext x
    refine Dense.induction (s := range X) (denseRange_denseSeq E)
      (P := fun y => (mix (A i) q.val).val y = (d (b (A i)) q.val).val y)
      ?_ (isClosed_eq (cv _) (cv _)) x
    rintro _ ⟨j,rfl⟩
    by_contra hn
    obtain ⟨n,hn'⟩ := small_recip (dist_pos.mpr hn)
    exact hn'.not_ge (show H i j q q < 1/((n:ℝ)+1) from
      interior_subset (mem_iInter.mp hq ((i,j),n))).le
  have hm : Continuous fun a : ℝ => mix a q.val :=
    (right _).comp (d_joint.comp (continuous_id.prodMk continuous_const))
  refine ⟨q.val,q.property.1,q.property.2,?_⟩
  refine Dense.induction (s := range A) (denseRange_denseSeq ℝ)
    (P := fun a => mix a q.val = d (mass (mix a q.val)) q.val) ?_
    (isClosed_eq hm (d_joint.comp ((mc.comp hm).prodMk continuous_const)))
  rintro _ ⟨i,rfl⟩
  rw [eq,dm,q.property.2,mul_one,Real.norm_of_nonneg (zero_le_one.trans (hb _).1)]
end Hanson.KM
