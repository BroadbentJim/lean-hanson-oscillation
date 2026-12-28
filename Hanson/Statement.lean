import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

open Filter Topology
open scoped ENNReal

namespace Hanson

abbrev Value := Set.Icc (0 : ℝ) 1
abbrev SeqLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :=
  lp (fun _ : ℕ => 𝕜) p

def Free (U : Ultrafilter ℕ) : Prop :=
  (U : Filter ℕ) ≤ atTop

noncomputable def uLim (U : Ultrafilter ℕ) (f : ℕ → Value) : Value :=
  (Ultrafilter.map f U).lim

def Commutes (A : ℕ → ℕ → Value) : Prop :=
  ∀ U V : Ultrafilter ℕ, Free U → Free V →
    uLim U (fun i => uLim V (A i)) =
      uLim V (fun j => uLim U (fun i => A i j))

def BddSeq {E : Type*} [Norm E] (x : ℕ → E) : Prop :=
  ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R

def DoubleLimit {E : Type*} [NormedAddCommGroup E] (F : E → Value) : Prop :=
  ∀ x y : ℕ → E, BddSeq x → BddSeq y →
    Commutes (fun i j => F (x i + y j))

section Target

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def UnitBlocks (u : ℕ → SeqLp 𝕜 p) : Prop :=
  (∀ j, ‖u j‖ = 1) ∧
  ∃ m : ℕ → ℕ, StrictMono m ∧
    ∀ j i : ℕ, u j i ≠ 0 → m j ≤ i ∧ i < m (j + 1)

def InBlockSphere (u : ℕ → SeqLp 𝕜 p) (x : SeqLp 𝕜 p) : Prop :=
  x ∈ (Submodule.span 𝕜 (Set.range u)).topologicalClosure ∧ ‖x‖ = 1

end Target

/-- The public goal. Prove this proposition for every indicated scalar field
and finite exponent. A common strict margin controls the supremum. -/
def Theorem12 (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  p ≠ ⊤ →
  ∀ F : SeqLp 𝕜 p → Value, UniformContinuous F → DoubleLimit F →
  ∀ ε : ℝ, 0 < ε →
  ∃ u : ℕ → SeqLp 𝕜 p, UnitBlocks u ∧
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < ε ∧
    ∀ x y, InBlockSphere u x → InBlockSphere u y → dist (F x) (F y) ≤ δ

end Hanson
