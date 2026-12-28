import Main.Symmetry
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace K E] [IsScalarTower ℝ K E]

def un (p : Ty E) := d (mass p)⁻¹ p
theorem un_mass {p : Ty E} (h : 0 < mass p) : mass (un p) = 1 := by
  rw [un,dm,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_cancel₀ h.ne']

def slice (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {p : Ty E | Sym p ∧ mass p = 1}

theorem slice_cpt : IsCompact (slice E) := by
  apply (compact_mass 1).of_isClosed_subset
  · exact (isClosed_eq (dc (-1:ℝ)) continuous_id).inter (isClosed_eq mc continuous_const)
  · exact fun p hp => hp.2.le

theorem dfix {a : K} {q : Ty E} (h : d a q = q) (r : ℝ) : d a (d r q) = d r q := by
  rw [← commuteD,h]

omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] in
theorem d_swap (a b : K) (q : Ty E) : d a (d b q) = d b (d a q) := by
  rw [dd,mul_comm,dd]

theorem near_pow (a : K) (ha : ‖a‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, dist (a^(n+1)) 1 < ε := by
  have : ProperSpace K := FiniteDimensional.proper_rclike K K
  obtain ⟨x,_,f,hf,ht⟩ := (isCompact_closedBall (0 : K) 1).tendsto_subseq
    (x := fun n : ℕ => a^n) (by intro n; simp [Metric.mem_closedBall,ha])
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht _ (half_pos he)
  have h : dist (a^f (N+1)) (a^f N) < ε :=
    (dist_triangle_right _ _ x).trans_lt (by
      have hi : dist (a^f (N+1)) x < ε/2 := hN _ (Nat.le_succ N)
      have hj : dist (a^f N) x < ε/2 := hN _ le_rfl
      linarith)
  have hlt : f N < f (N+1) := hf (Nat.lt_succ_self N)
  refine ⟨f (N+1) - f N - 1,?_⟩
  rw [show f (N+1) = (f (N+1) - f N - 1 + 1) + f N by omega,pow_add,dist_eq_norm,
    ← sub_one_mul,norm_mul,norm_pow,ha,one_pow,mul_one,← dist_eq_norm] at h
  exact h

variable [SeparableSpace E] [Fact (NormStable (X := E))]

def orbit (a : K) (p : Ty E) : ℕ → Ty E
  | 0 => p
  | n+1 => op (orbit a p n) (d (a^(n+1)) p)

omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] in
theorem orbit_shift (a : K) (p : Ty E) (n : ℕ) (x : E) :
    dist ((d a (orbit a p n)).val x) ((orbit a p n).val x) ≤ dist (a^(n+1)) 1 * mass p := by
  have aux (m : ℕ) : ∃ q, d a (orbit a p m) = op (d (a^(m+1)) p) q ∧ orbit a p m = op p q := by
    induction m with
    | zero => exact ⟨pt 0,by simp [orbit],by simp [orbit]⟩
    | succ m ih =>
      obtain ⟨q,e,f⟩ := ih
      refine ⟨op q (d (a^(m+1)) p),?_,?_⟩
      · rw [orbit,dop,e,dd,← pow_succ',comm,comm (d (a^(m+1)) p) q]
      · rw [orbit,f,assoc]
  obtain ⟨q,e,f⟩ := aux n
  rw [e,f]
  exact op_dist (fun y => by simpa using dlip (a^(n+1)) 1 p y) q x

def invSet (a : K) := {q : Ty E | d a q = q}
omit [NormedSpace ℝ E] [IsScalarTower ℝ K E] [SeparableSpace E] [Fact (NormStable (X := E))] in
theorem inv_closed (a : K) : IsClosed (invSet (E := E) a) := isClosed_eq (dc a) continuous_id

theorem add_phase {C : Set (Ty E)} (hc : IsCompact C) (hn : C.Nonempty)
    (hs : C ⊆ slice E)
    (ho : ∀ a : K, ∀ p ∈ C, ∀ n, un (orbit a p n) ∈ C)
    {a : K} (ha : ‖a‖ = 1) : (C ∩ invSet a).Nonempty := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨sp,mp'⟩ := hs hp
  have hs' (b : K) : Sym (d b p) := by unfold Sym; rw [commuteD,show d (-1:ℝ) p = p from sp]
  have hm (n : ℕ) : 1 ≤ mass (orbit a p n) := by
    induction n with
    | zero => exact mp'.ge
    | succ n ih => rw [orbit,comm]; exact ih.trans (below (hs' _) _ 0)
  choose k hk using fun n : ℕ => near_pow a ha (by positivity : 0 < 1 / ((n:ℝ)+1))
  let v n := un (orbit a p (k n))
  obtain ⟨q,hq,f,hf,ht⟩ := hc.tendsto_subseq (x := v) (fun n => ho _ p hp _)
  refine ⟨q,hq,Subtype.ext ?_⟩
  funext x
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  refine le_of_tendsto_of_tendsto (((((ev x).comp (dc a)).tendsto q).comp ht).dist
    (((ev x).tendsto q).comp ht)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf.tendsto_atTop) ?_
  apply Eventually.of_forall
  intro i
  let n := k (f i)
  let r := (mass (orbit a p n))⁻¹
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans_le (hm n))
  change dist ((d a (d r (orbit a p n))).val x) ((d r (orbit a p n)).val x) ≤ 1 / ((f i:ℝ)+1)
  rw [← commuteD]
  change dist (dr r _ x) (dr r _ x) ≤ _
  simp only [dr,ite_eq_right hr.ne',Real.norm_of_nonneg (show 0 ≤ r from hr.le)]
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hr,← Real.dist_eq]
  apply le_trans (mul_le_of_le_one_left dist_nonneg (show r ≤ 1 from inv_le_one_of_one_le₀ (hm n)))
  exact (orbit_shift _ _ _ _).trans (by rw [mp',mul_one]; exact (hk _).le)

end Hanson.KM
