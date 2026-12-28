import Main.Logic
noncomputable section
namespace Hanson.Logic
universe u v w

theorem sup_bound {I : Type*} [Nonempty I] (f g : I → Value) {ε : ℝ}
    (h : ∀ i, dist (f i) (g i) ≤ ε) :
    (⨆ i, f i).val - (⨆ i, g i).val ≤ ε := by
  rw [sub_le_iff_le_add, Set.Icc.coe_iSup zero_le_one]
  refine ciSup_le fun i => ?_
  have hi : (g i).val ≤ (⨆ j, g j).val := le_iSup g i
  have hd := h i
  rw [Subtype.dist_eq,Real.dist_eq] at hd
  linarith [(abs_le.mp hd).2]

theorem inf_bound {I : Type*} [Nonempty I] (f g : I → Value) {ε : ℝ}
    (h : ∀ i, dist (f i) (g i) ≤ ε) :
    (⨅ i, f i).val - (⨅ i, g i).val ≤ ε := by
  rw [sub_le_comm, Set.Icc.coe_iInf zero_le_one (S := g)]
  refine le_ciInf fun i => ?_
  have hi : (⨅ j, f j).val ≤ (f i).val := iInf_le f i
  have hd := h i
  rw [Subtype.dist_eq,Real.dist_eq] at hd
  linarith [(abs_le.mp hd).2]

theorem quant_uc {X I : Type*} [MetricSpace X] [MetricSpace I]
    (op : (I → Value) → Value)
    (ho : ∀ f g : I → Value, ∀ {ε : ℝ}, (∀ i, dist (f i) (g i) ≤ ε) →
      (op f).val - (op g).val ≤ ε)
    {f : X × I → Value} (hf : UniformContinuous f) :
    UniformContinuous fun x => op fun i => f (x,i) := by
  rw [Metric.uniformContinuous_iff_le] at *
  intro ε he
  obtain ⟨δ,hδ,h⟩ := hf ε he
  refine ⟨δ,hδ,?_⟩
  have aux (x y : X) (hd : dist x y ≤ δ) :=
    ho (fun i => f (x,i)) (fun i => f (y,i)) (ε := ε)
      (fun i => h (by rw [Prod.dist_eq, dist_self]; exact max_le hd hδ.le))
  intro x y hxy
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [aux y x ((dist_comm _ _).trans_le hxy)],aux x y hxy⟩

variable {S : Type v} {L : Lang.{v,w} S} {a b : Ctx S}

theorem Formula.uc (M : Model L) (p : Formula L a) : UniformContinuous (p.eval M) := by
  induction p with
  | rel p => exact M.relUC p
  | sub p t ih => exact ih.comp (t.uc M)
  | conn n f h p ih =>
    exact (CompactSpace.uniformContinuous_of_continuous h).comp
      (uniformContinuous_pi.mpr ih)
  | @sup a s p ih =>
    exact quant_uc (X := Env M.D a) (I := (M.D s).carrier) iSup sup_bound
      (f := p.eval M) ih
  | @inf a s p ih =>
    exact quant_uc (X := Env M.D a) (I := (M.D s).carrier) iInf inf_bound
      (f := p.eval M) ih

def theory (M : Model L) (p : Formula L .empty) := p.eval M PUnit.unit

def StableAt (M : Model.{u,v,w} L) : Prop :=
    ∀ {a b : Ctx S} (φ : Formula L (.pair a b))
      (x : ℕ → Env M.D a) (y : ℕ → Env M.D b) (ε : ℝ), 0 < ε →
      ∃ i j : ℕ, i < j ∧ dist (φ.eval M (x i,y j)) (φ.eval M (x j,y i)) < ε

/-- Stability in all models of a complete continuous theory. -/
def Stable (T : Formula L .empty → Value) : Prop :=
  ∀ M : Model.{u,v,w} L, theory M = T → StableAt M

theorem stable_commutes (M : Model.{u,v,w} L) (h : StableAt M)
    (φ : Formula L (.pair a b)) (x : ℕ → Env M.D a) (y : ℕ → Env M.D b) :
    Commutes fun i j => φ.eval M (x i,y j) :=
  StableMatrix.commutes fun i j => h φ (x ∘ i) (y ∘ j)

end Hanson.Logic
