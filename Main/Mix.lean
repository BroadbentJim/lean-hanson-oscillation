import Main.Cone
import Main.Taper
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]
local infixl:70 " ⋆ " => op

def fold (v : ℕ → Ty E) : ℕ → Ty E
  | 0 => pt 0
  | n+1 => fold v n ⋆ v n

def mix (a : ℝ) (q : Ty E) := q ⋆ d a q

theorem mix_add (a : ℝ) (q p : Ty E) : mix a (q ⋆ p) = mix a q ⋆ mix a p := by
  unfold mix
  rw [dop,shuf]
theorem mix_d (a r : ℝ) (q : Ty E) : mix a (d r q) = d r (mix a q) := by
  unfold mix
  rw [dop,dd,dd,mul_comm a]
theorem mix_bound (a : ℝ) (q : Ty E) : mass (mix a q) ≤ (1+|a|)*mass q := by
  unfold mix
  exact (mass_add _ _).trans (by rw [dm,Real.norm_eq_abs,add_mul,one_mul])

omit [NormedSpace ℝ E] in
theorem fold_map (v : ℕ → Ty E) (n : ℕ) (f : Ty E → Ty E) (h : f (pt 0) = pt 0)
    (ha : ∀ p q, f (p ⋆ q) = f p ⋆ f q) : f (fold v n) = fold (f ∘ v) n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [fold,ha,ih,fold];rfl

theorem fold_d (v : ℕ → Ty E) (n : ℕ) (r : ℝ) : d r (fold v n) = fold (d r ∘ v) n :=
  fold_map _ _ _ (by simp) (dop r)

theorem fold_mix (v : ℕ → Ty E) (n : ℕ) (a : ℝ) :
    mix a (fold v n) = fold (mix a ∘ v) n := fold_map _ _ _ (by simp [mix]) (mix_add a)

omit [NormedSpace ℝ E] in
theorem fold_shift (v : ℕ → Ty E) (n : ℕ) :
    fold (fun k => v (k+1)) n ⋆ v 0 = fold v n ⋆ v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,assoc,comm (v (n+1)),← assoc,ih,fold]

omit [NormedSpace ℝ E] in
theorem fold_le {u v : ℕ → Ty E} (h : ∀ k x, (u k).val x ≤ (v k).val x)
    (n : ℕ) (x : E) : (fold u n).val x ≤ (fold v n).val x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fold,fold]
    refine (op_le (q := fold v n) ih (u n) x).trans ?_
    · rw [comm,comm (fold v n)]
      exact op_le (h n) _ x

variable {C : Set (Ty E)}
theorem Cone.zero (hc : Cone C) : pt 0 ∈ C := by
  obtain ⟨p,hp,_⟩ := hc.unit
  simpa using hc.scale 0 hp

theorem Cone.fold (hc : Cone C) {v : ℕ → Ty E} (h : ∀ n, v n ∈ C) (n : ℕ) :
    KM.fold v n ∈ C := by
  induction n with
  | zero => exact hc.zero
  | succ n ih => exact hc.add ih (h n)

theorem mass_part (hc : Cone C) {v : ℕ → Ty E} (h : ∀ n, v n ∈ C) {k n : ℕ}
    (hk : k < n) : mass (v k) ≤ mass (fold v n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fold]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h'
    · exact below (hc.sym (hc.fold h _)) _ 0
    · rw [comm]
      exact (ih h').trans (below (hc.sym (h n)) _ 0)

theorem taper_mix (hc : Cone C) (a : ℝ) {r : ℝ} (hr : 1 < r) (R : ℝ) :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ 1+|a| ∧ ∃ q t : Ty E, q ∈ C ∧ R < mass q ∧
      (∀ x, dist (t.val x) ((d b q).val x) ≤ b+b) ∧
      (∀ x, (mix a q).val x ≤ (d r t).val x) ∧
      (∀ x, t.val x ≤ (d r (mix a q)).val x) := by
  obtain ⟨p,hp,hm⟩ := hc.unit
  let u (n : ℕ) := (mix a)^[n] p
  have us (n) : u (n+1) = mix a (u n) := Function.iterate_succ_apply' _ _ _
  have hu (n) : u n ∈ C := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [us]; exact hc.add ih (hc.scale a ih)
  have lo (n) : 1 ≤ mass (u n) := by
    induction n with
    | zero => exact hm.ge
    | succ n ih =>
      rw [us,mix,comm]
      exact ih.trans (below (hc.sym (hc.scale a (hu n))) _ 0)
  have hi (n) : mass (u n) ≤ (1+|a|)^n := by
    induction n with
    | zero => rw [pow_zero];exact hm.le
    | succ n ih =>
      rw [us,pow_succ']
      exact (mix_bound a _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  obtain ⟨b,N,w,hb,hb',w0,wN,⟨k,hk,hk'⟩,hw,h1,h2⟩ :=
    taper (fun n => mass (u n)) (by linarith [abs_nonneg a]) hr lo hi R
  let v (i : ℕ) := d (w i) (u i)
  let z (i : ℕ) := v (i+1)
  have hv (i) : v i ∈ C := hc.scale _ (hu i)
  have vm (i) : mass (v i) = w i * mass (u i) := by
    unfold v; rw [dm,Real.norm_of_nonneg (hw i).le]
  have bp := zero_lt_one.trans_le hb
  have rp := zero_lt_one.trans hr
  refine ⟨b,hb,hb',fold v N,d b (fold z N),hc.fold hv _,?_,?_,?_,?_⟩
  · exact hk'.trans_le ((vm k).ge.trans (mass_part hc hv hk))
  · intro x
    have he : d b (fold z N) ⋆ d b (v 0) = d b (fold v N) ⋆ d b (v N) := by
      unfold z; rw [← dop,← dop,fold_shift]
    have h0 := op_bound (d b (v 0)) (d b (fold z N)) x
    have hn := op_bound (d b (v N)) (d b (fold v N)) x
    rw [comm,he,dm,vm,w0,show mass (u 0) = 1 from hm,Real.norm_of_nonneg bp.le,mul_one,mul_one] at h0
    rw [comm,dm,vm,wN,Real.norm_of_nonneg bp.le,mul_one] at hn
    exact (dist_triangle_left _ _ _).trans (add_le_add h0 hn)
  · intro x
    rw [fold_mix,fold_d,fold_d]
    apply fold_le _ N x
    intro i y
    change (mix a (d (w i) (u i))).val y ≤ (d r (d b (d (w (i+1)) (u (i+1))))).val y
    rw [mix_d,← us,dd b,dd]
    exact monoD (hc.sym (hu _)) (hw _).le (h1 i) _
  · intro x
    rw [fold_mix,fold_d,fold_d]
    apply fold_le _ N x
    intro i y
    change (d b (d (w (i+1)) (u (i+1)))).val y ≤ (d r (mix a (d (w i) (u i)))).val y
    rw [mix_d,← us,dd b,dd]
    exact monoD (hc.sym (hu _)) (mul_nonneg bp.le (hw _).le) (h2 i) _
end Hanson.KM
