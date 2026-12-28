import Main.Phase
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Hanson.KM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeparableSpace E] [Fact (NormStable (X := E))]

structure Cone (C : Set (Ty E)) : Prop where
  closed : IsClosed C
  unit : ∃ q ∈ C, mass q = 1
  sym : ∀ {q}, q ∈ C → Sym q
  scale : ∀ a : ℝ, ∀ {q}, q ∈ C → d a q ∈ C
  add : ∀ {p q}, p ∈ C → q ∈ C → op p q ∈ C

def MinimalCone (C : Set (Ty E)) := Cone C ∧ ∀ D ⊆ C, Cone D → C ⊆ D

theorem minimal {B : Set (Ty E)} (hb : Cone B) :
    ∃ C ⊆ B, MinimalCone C := by
  let F := {C : Set (Ty E) | Cone C}
  have hc : ∀ c ⊆ F, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ b ∈ F, ∀ s ∈ c, b ⊆ s := by
    intro c hsub hchain hne
    have hC (s : c) : Cone s.val := hsub s.property
    have : Nonempty ↥c := hne.to_subtype
    let U (s : c) := slice E ∩ s.val
    have hd : Directed (· ⊇ ·) U := by
      intro s t
      by_cases e : s.val = t.val
      · have := Subtype.ext e; subst t; exact ⟨s,le_rfl,le_rfl⟩
      rcases hchain s.property t.property e with h|h
      · exact ⟨s,le_rfl,inter_subset_inter_right _ h⟩
      · exact ⟨t,inter_subset_inter_right _ h,le_rfl⟩
    have hn (s : c) : (U s).Nonempty := by
      obtain ⟨p,hp,he⟩ := (hC s).unit
      exact ⟨p,⟨(hC s).sym hp,he⟩,hp⟩
    have hk (s : c) : IsCompact (U s) := slice_cpt.inter_right (hC s).closed
    obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      U hd hn hk (fun s => (hk s).isClosed)
    obtain ⟨s,hs⟩ := hne
    refine ⟨⋂₀ c,⟨isClosed_sInter (fun t ht => (hC ⟨t,ht⟩).closed),
      ⟨q,mem_sInter.mpr (fun t ht => (mem_iInter.mp hq ⟨t,ht⟩).2),
        (mem_iInter.mp hq ⟨s,hs⟩).1.2⟩,
      fun hp => (hC ⟨s,hs⟩).sym (mem_sInter.mp hp s hs),?_,?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · intro a p hp
      exact mem_sInter.mpr fun t ht => (hC ⟨t,ht⟩).scale a (mem_sInter.mp hp t ht)
    · intro p r hp hr
      exact mem_sInter.mpr fun t ht =>
        (hC ⟨t,ht⟩).add (mem_sInter.mp hp t ht) (mem_sInter.mp hr t ht)
  obtain ⟨C,hCB,hmin⟩ := zorn_superset_nonempty F hc B hb
  exact ⟨C,hCB,hmin.1,fun D hD hd => hmin.2 hd hD⟩

variable (K : Type*) [RCLike K] [NormedSpace K E] [IsScalarTower ℝ K E]
def Round (q : Ty E) := ∀ a : K, ‖a‖ = 1 → d a q = q

theorem round_cone (hi : ¬ FiniteDimensional K E) :
    Cone {q : Ty E | Sym q ∧ Round K q} := by
  let I := {a : K // ‖a‖ = 1}
  let P (a : I) := invSet (E := E) a.val
  have cl (a : I) : IsClosed (P a) := inv_closed _
  have ex (s : Finset I) : (slice E ∩ ⋂ a ∈ s, P a).Nonempty := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p,hp,hm⟩ := first_sym hi
      exact ⟨un p,⟨hp.scale _,un_mass hm⟩,by simp⟩
    | @insert a s _ ih =>
      have hc := slice_cpt.inter_right
        (isClosed_iInter (fun i => isClosed_iInter (fun _ : i ∈ s => cl i)))
      have h := add_phase hc ih inter_subset_left (a := a.val)
      have ho : ∀ b : K, ∀ p ∈ slice E ∩ ⋂ i ∈ s, P i, ∀ n,
          un (orbit b p n) ∈ slice E ∩ ⋂ i ∈ s, P i := by
        rintro b p ⟨⟨hp,hm⟩,hf⟩ n
        have aux (m : ℕ) : Sym (orbit b p m) ∧ 1 ≤ mass (orbit b p m) ∧
            ∀ i ∈ s, d i.val (orbit b p m) = orbit b p m := by
          induction m with
          | zero => exact ⟨hp,hm.ge,fun i hi => mem_iInter₂.mp hf i hi⟩
          | succ m ih =>
            have hd : Sym (d (b^(m+1)) p) := by unfold Sym; rw [commuteD,show d (-1:ℝ) p = p from hp]
            rw [orbit]
            refine ⟨ih.1.add hd,?_,?_⟩
            · rw [comm]; exact ih.2.1.trans (below hd _ 0)
            · intro i hi
              have he : d i.val p = p := mem_iInter₂.mp hf i hi
              rw [dop,ih.2.2 i hi,d_swap i.val,he]
        exact ⟨⟨(aux n).1.scale _,un_mass (zero_lt_one.trans_le (aux n).2.1)⟩,
          mem_iInter₂.mpr fun i hi => dfix ((aux n).2.2 i hi) _⟩
      obtain ⟨p,⟨hp,hf⟩,ha⟩ := h ho a.property
      exact ⟨p,hp,mem_iInter₂.mpr fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact ha
        · exact mem_iInter₂.mp hf i hi⟩
  obtain ⟨p,⟨hp,hm⟩,hf⟩ := slice_cpt.inter_iInter_nonempty P cl ex
  refine ⟨?_,⟨p,⟨hp,fun a ha => mem_iInter.mp hf ⟨a,ha⟩⟩,hm⟩,fun h => h.1,?_,?_⟩
  · apply IsClosed.inter (isClosed_eq (dc (-1:ℝ)) continuous_id) (s₂ := {q | Round K q})
    apply isClosed_of_closure_subset
    intro q hq a ha
    exact closure_minimal (s := {q : Ty E | Round K q}) (fun _ h => h a ha) (inv_closed a) hq
  · intro r q h
    exact ⟨h.1.scale _,fun a ha => dfix (h.2 a ha) r⟩
  · intro q r h k
    exact ⟨h.1.add k.1,fun a ha => by rw [dop,h.2 _ ha,k.2 _ ha]⟩

end Hanson.KM
