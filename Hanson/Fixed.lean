import Hanson.Category

open TopologicalSpace Set
namespace Hanson

section Binary

variable {X : Type*}

/-- Both expressions share their second input. -/
def Shared (B : X → X → X) (T : X → X) (s : X) : Prop :=
  ∃ u v w : X, s = B u w ∧ T s = B v w

/-- Use the subtype of the minimal family for X. B 0 is the first projection. -/
theorem shared_exists [Nonempty X] (B : ℕ → X → X → X) (T : X → X)
    (base : ∀ x y, B 0 x y = x)
    (pres : ∀ n x y, T (B n x y) = B n (T x) (T y))
    (swap : ∀ n x y z, B (n+1) x (B n y z) = B (n+1) y (B n x z))
    (n : ℕ) : ∃ s, Shared (B n) T s := by
  induction n with
  | zero =>
    obtain ⟨q⟩ := ‹Nonempty X›
    exact ⟨q, q, T q, q, (base q q).symm, (base (T q) q).symm⟩
  | succ n ih =>
    obtain ⟨s, u, v, w, hs, ht⟩ := ih
    have h₁ : T s = B n (T u) (T w) :=
      (congrArg T hs).trans (pres n u w)
    have h₂ : T (T s) = B n (T v) (T w) :=
      (congrArg T ht).trans (pres n v w)
    refine ⟨B (n+1) u (T s), u, T v, T s, rfl, ?_⟩
    calc
      T (B (n+1) u (T s)) = B (n+1) (T u) (T (T s)) := pres _ _ _
      _ = B (n+1) (T u) (B n (T v) (T w)) := congrArg (B (n+1) (T u)) h₂
      _ = B (n+1) (T v) (B n (T u) (T w)) := swap _ _ _ _
      _ = B (n+1) (T v) (T s) := congrArg (B (n+1) (T v)) h₁.symm

theorem shared_closed_under (B M : X → X → X) (T : X → X)
    (pres : ∀ x y, T (M x y) = M (T x) (T y))
    (inter : ∀ x y z w, M (B x y) (B z w) = B (M x z) (M y w))
    {s t : X} (hs : Shared B T s) (ht : Shared B T t) :
    Shared B T (M s t) := by
  obtain ⟨a, b, c, ha, hb⟩ := hs
  obtain ⟨d, e, f, hd, he⟩ := ht
  refine ⟨M a d, M b e, M c f, ?_, ?_⟩
  · rw [ha, hd, inter]
  · rw [pres, hb, he, inter]

end Binary



section Family
variable {X A : Type*} [TopologicalSpace X]

def Invariant (M : A → X → X → X) (C : Set X) : Prop :=
  ∀ a x y, x ∈ C → y ∈ C → M a x y ∈ C

theorem inv_closure {M : A → X → X → X}
    (hl : ∀ a y, Continuous fun x => M a x y)
    (hr : ∀ a x, Continuous (M a x))
    {S : Set X} (hs : Invariant M S) : Invariant M (closure S) := by
  intro a x y hx hy
  have h : S ⊆ (fun z => M a z y) ⁻¹' closure S := by
    intro z hz
    have h' : S ⊆ M a z ⁻¹' closure S :=
      fun w hw => subset_closure (hs a z w hz hw)
    exact closure_minimal h' (isClosed_closure.preimage (hr a z)) hy
  exact closure_minimal h (isClosed_closure.preimage (hl a y)) hx

/-- Equipping a minimal closed invariant set with its own operations turns
nonempty invariant subsets into dense subsets. -/
theorem minimal_family [CompactSpace X] [Nonempty X] [T2Space X]
    (M : A → X → X → X)
    (hl : ∀ a y, Continuous fun x => M a x y)
    (hr : ∀ a x, Continuous (M a x)) :
    ∃ C : Set X, C.Nonempty ∧ IsClosed C ∧ ∃ m : A → C → C → C,
      (∀ a x y, (m a x y : X) = M a x y) ∧
      (∀ S : Set C, S.Nonempty → Invariant m S → Dense S) := by
  let F := {S : Set X | S.Nonempty ∧ IsClosed S ∧ Invariant M S}
  have hu : univ ∈ F := ⟨univ_nonempty, isClosed_univ, fun _ _ _ _ _ => mem_univ _⟩
  have hc : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ b ∈ F, ∀ s ∈ c, b ⊆ s := by
    intro c hsub hchain hne
    let : Nonempty ↥c := hne.to_subtype
    have hd : DirectedOn (· ⊇ ·) c := by
      intro s hs t ht
      by_cases e : s = t
      · subst t
        exact ⟨s, hs, le_rfl, le_rfl⟩
      rcases hchain hs ht e with h | h
      · exact ⟨s, hs, le_rfl, h⟩
      · exact ⟨t, ht, h, le_rfl⟩
    have hn := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      hd (fun s hs => (hsub hs).1) (fun s hs => (hsub hs).2.1.isCompact)
        (fun s hs => (hsub hs).2.1)
    refine ⟨⋂₀ c, ⟨hn, isClosed_sInter (fun s hs => (hsub hs).2.1), ?_⟩,
      fun _ hs => sInter_subset_of_mem hs⟩
    intro a x y hx hy
    exact mem_sInter.mpr fun s hs =>
      (hsub hs).2.2 a x y (mem_sInter.mp hx s hs) (mem_sInter.mp hy s hs)
  obtain ⟨C, _, hmin⟩ := zorn_superset_nonempty F hc univ hu
  have hC : C ∈ F := hmin.1
  let m (a : A) (x y : C) : C := ⟨M a x y, hC.2.2 a x y x.property y.property⟩
  refine ⟨C, hC.1, hC.2.1, m, fun _ _ _ => rfl, ?_⟩
  intro S hS hi
  let R := Subtype.val '' S
  have ri : Invariant M R := by
    rintro a _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨m a x y, hi a x y hx hy, rfl⟩
  have sub : closure R ⊆ C :=
    closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact x.property) hC.2.1
  have hmem : closure R ∈ F :=
    ⟨(hS.image Subtype.val).mono subset_closure, isClosed_closure, inv_closure hl hr ri⟩
  have hle : C ⊆ closure R := hmin.2 hmem sub
  intro x
  rw [closure_subtype]
  exact hle x.property

end Family

/-- Pointwise coordinates suffice. Approximate solutions can be chosen
separately for each operation and coordinate. -/
theorem binary_fixed {X A D : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace A] [SeparableSpace A]
    [TopologicalSpace D] [SeparableSpace D] [Nonempty D]
    (M : A → X → X → X) (w : ℕ → A) (ev : X → D → Value)
    (hl : ∀ a y, Continuous fun x => M a x y)
    (hr : ∀ a x, Continuous (M a x))
    (hv : ∀ d, Continuous fun x => ev x d)
    (hd : ∀ x, Continuous (ev x))
    (ha : ∀ x d, Continuous fun a => ev (M a x x) d)
    (inter : ∀ a b x y z u, M a (M b x y) (M b z u) = M b (M a x z) (M a y u))
    (base : ∀ x y, M (w 0) x y = x)
    (swap : ∀ n x y z, M (w (n+1)) x (M (w n) y z) = M (w (n+1)) y (M (w n) x z))
    (approx : ∀ d (ε : ℝ), 0 < ε → ∃ n, ∀ u v s,
      dist (ev (M (w n) u s) d) (ev (M (w n) v s) d) < ε) :
    ∃ x : X, ∀ a d, ev (M a x x) d = ev x d := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : Nonempty A := ⟨w 0⟩
  obtain ⟨C, hn, hc, m, hm, hmin⟩ := minimal_family M hl hr
  let : Nonempty ↥C := hn.to_subtype
  let : CompactSpace ↥C := isCompact_iff_compactSpace.mp hc.isCompact
  have mi : ∀ a b x y z u, m a (m b x y) (m b z u) = m b (m a x z) (m a y u) := by
    intro a b x y z u
    apply Subtype.ext
    simp only [hm]
    exact inter _ _ _ _ _ _
  have mb : ∀ x y, m (w 0) x y = x := by
    intro x y
    exact Subtype.ext ((hm _ _ _).trans (base _ _))
  have ms : ∀ n x y z, m (w (n+1)) x (m (w n) y z) = m (w (n+1)) y (m (w n) x z) := by
    intro n x y z
    apply Subtype.ext
    simp only [hm]
    exact swap _ _ _ _
  have hdense (a : A) (d : D) (ε : ℝ) (he : 0 < ε) :
      Dense {x : C | dist (ev (M a x x) d) (ev x d) < ε} := by
    let T (s : C) := m a s s
    have ht : ∀ b x y, T (m b x y) = m b (T x) (T y) :=
      fun b x y => mi a b x y x y
    obtain ⟨n, h⟩ := approx d ε he
    have hn' : {s | Shared (m (w n)) T s}.Nonempty :=
      shared_exists (fun k => m (w k)) T mb (fun k => ht (w k)) ms n
    have hi : Invariant m {s | Shared (m (w n)) T s} :=
      fun b _ _ => shared_closed_under _ _ T (ht b) (mi b (w n))
    apply (hmin _ hn' hi).mono
    rintro s ⟨u,v,z,hs,hs'⟩
    change dist (ev (M a s s) d) (ev s d) < ε
    rw [← hm a s s]
    change dist (ev (T s) d) (ev s d) < ε
    rw [hs', hs, hm, hm]
    exact h v u z
  let aa := denseSeq A
  let dd := denseSeq D
  let G (j : ℕ × ℕ) (x y : C) := ev (M (aa j.1) x y) (dd j.2)
  let g (j : ℕ × ℕ) (x : C) := ev x (dd j.2)
  obtain ⟨x, hx⟩ := simultaneous G g
    (fun j y => (hv _).comp ((hl (aa j.1) y).comp continuous_subtype_val))
    (fun j x => (hv _).comp ((hr (aa j.1) x).comp continuous_subtype_val))
    (fun j => (hv _).comp continuous_subtype_val)
    (fun j => hdense (aa j.1) (dd j.2))
  refine ⟨x, fun a d => ?_⟩
  have h1 (i : ℕ) : ∀ z, ev (M (aa i) x x) z = ev x z := by
    refine Dense.induction (s := range dd) (denseRange_denseSeq D)
      (P := fun z => ev (M (aa i) x x) z = ev x z)
      ?_ (isClosed_eq (hd (M (aa i) x x)) (hd x))
    rintro _ ⟨j,rfl⟩
    exact hx (i,j)
  refine Dense.induction (s := range aa) (denseRange_denseSeq A)
    (P := fun b => ev (M b x x) d = ev x d) ?_
    (isClosed_eq (ha _ _) continuous_const) a
  rintro _ ⟨i,rfl⟩
  exact h1 i d

end Hanson
