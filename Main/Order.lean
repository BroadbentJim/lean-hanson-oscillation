import Hanson
open Filter Topology
namespace Hanson

def StableMatrix (A : ℕ → ℕ → Value) : Prop :=
  ∀ (i j : ℕ → ℕ) (ε : ℝ), 0 < ε →
    ∃ m n, m < n ∧ dist (A (i m) (j n)) (A (i n) (j m)) < ε

theorem triangle {A : ℕ → ℕ → Value} (hs : StableMatrix A)
    {U V : Ultrafilter ℕ} :
    (uLim V (fun j => uLim U (fun i => A i j))).val ≤
    (uLim U (fun i => uLim V (A i))).val := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨s,hs',hs''⟩ := exists_between hr'
  have row : ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (V : Filter ℕ), (A i j).val < r := by
    filter_upwards [((continuous_subtype_val.tendsto _).comp
      (tendsto_uLim U (fun i => uLim V (A i)))).eventually (gt_mem_nhds hr)] with i hi
    exact ((continuous_subtype_val.tendsto _).comp
      (tendsto_uLim V (A i))).eventually (gt_mem_nhds hi)
  have col : ∀ᶠ j in (V : Filter ℕ), ∀ᶠ i in (U : Filter ℕ), s < (A i j).val := by
    filter_upwards [((continuous_subtype_val.tendsto _).comp
      (tendsto_uLim V (fun j => uLim U (fun i => A i j)))).eventually (lt_mem_nhds hs'')] with j hj
    exact ((continuous_subtype_val.tendsto _).comp
      (tendsto_uLim U (fun i => A i j))).eventually (lt_mem_nhds hj)
  let S := {p : Set ℕ × Set ℕ // p.1 ∈ (U : Filter ℕ) ∧ p.2 ∈ (V : Filter ℕ)}
  have pick (p : S) : ∃ i j, i ∈ p.val.1 ∧ j ∈ p.val.2 ∧
      {x | s < (A x j).val} ∈ (U : Filter ℕ) ∧ {y | (A i y).val < r} ∈ (V : Filter ℕ) := by
    obtain ⟨i,hi,hi'⟩ := (row.and (eventually_mem_set.mpr p.property.1)).exists
    obtain ⟨j,hj,hj'⟩ := (col.and (eventually_mem_set.mpr p.property.2)).exists
    exact ⟨i,j,hi',hj',hj,hi⟩
  choose i j h using pick
  let step (p : S) : S :=
    ⟨(p.val.1 ∩ {x | s < (A x (j p)).val},p.val.2 ∩ {y | (A (i p) y).val < r}),
      inter_mem p.property.1 (h p).2.2.1,inter_mem p.property.2 (h p).2.2.2⟩
  let v : ℕ → S := Nat.rec ⟨(Set.univ,Set.univ),univ_mem,univ_mem⟩ (fun _ => step)
  have mono : Antitone (fun n => (v n).val) :=
    antitone_nat_of_succ_le fun _ => ⟨Set.inter_subset_left,Set.inter_subset_left⟩
  obtain ⟨m,n,hmn,hd⟩ := hs (i ∘ v) (j ∘ v) (s-r) (sub_pos.mpr hs')
  have hu : s < (A (i (v n)) (j (v m))).val :=
    ((mono (show m+1 ≤ n from hmn)).1 (h (v n)).1).2
  have hv : (A (i (v m)) (j (v n))).val < r :=
    ((mono (show m+1 ≤ n from hmn)).2 (h (v n)).2.1).2
  simp only [Function.comp_apply, Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
  linarith

theorem StableMatrix.commutes {A : ℕ → ℕ → Value} (h : StableMatrix A) : Commutes A := by
  intro U V _ _
  have ht : StableMatrix (fun i j => A j i) := by
    intro i j ε he
    obtain ⟨m,n,hmn,hd⟩ := h j i ε he
    exact ⟨m,n,hmn,(dist_comm _ _).trans_lt hd⟩
  exact Subtype.ext (le_antisymm (triangle (U := V) (V := U) ht)
    (triangle (U := U) (V := V) h))

end Hanson
