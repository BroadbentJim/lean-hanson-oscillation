import Hanson.Algebra
import Hanson.Fixed
import Hanson.Geometry

open Set Filter Topology TopologicalSpace
open scoped ENNReal
noncomputable section
namespace Hanson.Data

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : Data 𝕜 (SeqLp 𝕜 p))

def tailSet (m : ℕ) : Set F.P :=
  F.pt '' {u : Ball (SeqLp 𝕜 p) | Tail m u.val}

def Kset : Set F.P := ⋂ m, closure (F.tailSet m)
abbrev K := ↥F.Kset

instance compactK : CompactSpace F.K :=
  isCompact_iff_compactSpace.mp (isClosed_iInter (fun _ => isClosed_closure)).isCompact

instance nonemptyK : Nonempty F.K := by
  have hn (m) : (closure (F.tailSet m)).Nonempty := by
    obtain ⟨x, hx⟩ := tail_unit 𝕜 p m
    exact ⟨_, subset_closure ⟨⟨x,hx.1.le⟩, hx, rfl⟩⟩
  have hm : Antitone (fun m => closure (F.tailSet m)) := by
    intro m n h
    apply closure_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x, tail_weaken h hx,rfl⟩
  have he : F.Kset.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun m => closure (F.tailSet m)) (fun i j =>
        ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩) hn
      (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  exact he.to_subtype

theorem extendTail (q : F.K) (m : ℕ) {P : F.P → Prop}
    (hc : IsClosed {s | P s}) (h : ∀ u : Ball (SeqLp 𝕜 p), Tail m u.val → P (F.pt u)) : P q.val := by
  have hq : q.val ∈ closure (F.tailSet m) := mem_iInter.mp q.property m
  exact closure_minimal (s := F.tailSet m)
    (by rintro _ ⟨u,hu,rfl⟩; exact h u hu) hc hq

variable [SeparableSpace (SeqLp 𝕜 p)]

theorem escape (q : F.K) : ∃ u : ℕ → Ball (SeqLp 𝕜 p),
    (∀ i, Tail i (u i).val) ∧ Tendsto (fun i => F.pt (u i)) atTop (𝓝 q.val) := by
  let : MetricSpace F.P := metrizableSpaceMetric F.P
  have sel (m : ℕ) : ∃ u : Ball (SeqLp 𝕜 p), Tail m u.val ∧
      dist q.val (F.pt u) < 1 / ((m : ℝ)+1) := by
    have h : q.val ∈ closure (F.tailSet m) := mem_iInter.mp q.property m
    obtain ⟨_,⟨u,hu,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp h _ (by positivity :
      0 < 1 / ((m : ℝ)+1))
    exact ⟨u,hu,hd⟩
  choose u hu hv using sel
  exact ⟨u,hu,near_limit (u := fun _ => q.val) tendsto_const_nhds hv⟩

theorem conv_mem (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) (q r : F.K) (m : ℕ) :
    F.μ a.val.1 a.val.2 q.val r.val ∈ closure (Subtype.val '' F.tailSet m) := by
  let S := closure (Subtype.val '' F.tailSet m)
  refine F.extendTail q m (P := fun x => F.μ a.val.1 a.val.2 x r.val ∈ S)
    (isClosed_closure.preimage (F.μ_left _ _ _)) ?_
  intro u hu
  obtain ⟨k,hk,hb⟩ := hu.2.2
  refine F.extendTail r k (P := fun x => F.μ a.val.1 a.val.2 (F.pt u) x ∈ S)
    (isClosed_closure.preimage (F.μ_right _ _ _)) ?_
  intro v hv
  have h := tail_sum hp a hu hb hk.le hv
  rw [F.μ_pt]
  let z : Ball (SeqLp 𝕜 p) := ⟨_,h.1.le⟩
  exact subset_closure ⟨F.pt z, ⟨z,h,rfl⟩,rfl⟩

def M (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) (q r : F.K) : F.K := by
  have hc : F.μ a.val.1 a.val.2 q.val r.val ∈ closure (range F.prof) := by
    refine closure_minimal ?_ isClosed_closure (F.conv_mem hp a q r 0)
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine ⟨⟨_,hc⟩,mem_iInter.mpr fun m => ?_⟩
  rw [closure_subtype]
  exact F.conv_mem hp a q r m

theorem M_val (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) (q r : F.K) :
    (F.M hp a q r).val.val = F.μ a.val.1 a.val.2 q.val r.val := rfl

theorem M_left (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) (r : F.K) :
    Continuous fun q => F.M hp a q r := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  exact (F.μ_left a.val.1 a.val.2 r.val).comp continuous_subtype_val

theorem M_right (hp : p ≠ ⊤) (a : Coeff 𝕜 p.toReal) (q : F.K) :
    Continuous (F.M hp a q) := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  exact (F.μ_right a.val.1 a.val.2 q.val).comp continuous_subtype_val

theorem M_inter (hp : p ≠ ⊤) (a b : Coeff 𝕜 p.toReal) (x y z w : F.K) :
    F.M hp a (F.M hp b x y) (F.M hp b z w) =
    F.M hp b (F.M hp a x z) (F.M hp a y w) := by
  have ha := coeff_le (positive_exp hp) a
  have hb := coeff_le (positive_exp hp) b
  have hs (d : Coeff 𝕜 p.toReal) (hd : ‖d.val.1‖ ≤ 1 ∧ ‖d.val.2‖ ≤ 1) (u v : F.K) :=
    F.H_scale _ _ hd u.val v.val (F.M hp d u v).val (F.M_val hp d u v)
  have h := F.interchange _ _ _ _ ha hb x.val y.val z.val w.val
  rw [F.μ_shiftL _ _ _ _ _ (hs b hb x y), F.μ_shiftR _ _ _ _ _ (hs b hb z w),
      F.μ_shiftL _ _ _ _ _ (hs a ha x z), F.μ_shiftR _ _ _ _ _ (hs a ha y w)] at h
  apply Subtype.ext
  apply Subtype.ext
  rw [F.M_val,F.M_val]
  funext ⟨s,t⟩
  simpa only [F.μ_cancel] using congrFun h (s,2*t)

theorem M_swap (hp : p ≠ ⊤) (n : ℕ) (x y z : F.K) :
    let w := weight 𝕜 (positive_exp hp)
    F.M hp (w (n+1)) x (F.M hp (w n) y z) = F.M hp (w (n+1)) y (F.M hp (w n) x z) := by
  let w := weight 𝕜 (positive_exp hp)
  have hn := coeff_le (positive_exp hp) (w n)
  have hs (u : F.K) :=
    F.H_scale _ _ hn u.val z.val (F.M hp (w n) u z).val (F.M_val hp (w n) u z)
  have h := F.swap_mix _ _ _ _ hn (weight_succ (𝕜 := 𝕜) (positive_exp hp) n)
    x.val y.val z.val
  rw [F.μ_shiftR _ _ _ _ _ (hs y), F.μ_shiftR _ _ _ _ _ (hs x)] at h
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  rw [F.M_val,F.M_val]
  funext ⟨s,t⟩
  simpa only [F.μ_cancel] using congrFun h (s,2*t)

theorem fixed (hp : p ≠ ⊤) :
    ∃ q : F.K, ∀ a : Coeff 𝕜 p.toReal, F.μ a.val.1 a.val.2 q.val q.val = q.val.val := by
  let w := weight 𝕜 (positive_exp hp)
  have he (x y : F.K) : F.M hp (w 0) x y = x := by
    apply Subtype.ext
    apply Subtype.ext
    rw [F.M_val, show (w 0).val = (1,0) from weight_zero _]
    exact F.proj_one _ _
  have ha (d : SeqLp 𝕜 p × 𝕜) (ε : ℝ) (hε : 0 < ε) :
      ∃ n, ∀ x y z : F.K, dist ((F.M hp (w n) x z).val.val d)
        ((F.M hp (w n) y z).val.val d) < ε := by
    obtain ⟨δ,hδ,h⟩ := F.μ_small d ε hε
    have hc : Tendsto (fun n => 2 * (‖d.2‖ * cwt p.toReal n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((weight_lim (positive_exp hp)).const_mul ‖d.2‖).const_mul 2
    obtain ⟨n, hn⟩ := (hc.eventually (gt_mem_nhds hδ)).exists
    have hn' : 2 * ‖d.2 * (w n).val.1‖ ≤ δ := by
      change 2 * ‖d.2 * (cwt p.toReal n : 𝕜)‖ ≤ δ
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by unfold cwt; positivity)]
      exact hn.le
    exact ⟨n, fun x y z => h _ (w n).val.2 hn' x.val y.val z.val⟩
  obtain ⟨q,hq⟩ := binary_fixed (F.M hp) w (fun x => x.val.val)
    (F.M_left hp) (F.M_right hp) (fun d => (F.eval_cont d).comp continuous_subtype_val)
    (fun x => F.continuous_val x.val)
    (fun x d => (F.μ_coeff x.val x.val d).comp continuous_subtype_val)
    (F.M_inter hp) he (F.M_swap hp) ha
  exact ⟨q,fun a => funext (hq a)⟩

end Hanson.Data
