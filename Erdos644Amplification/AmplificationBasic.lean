module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Data.Nat.Choose.Basic

/-! The numerical data in Section 3, with the parameter r fixed. -/

open Filter

@[expose] public section

namespace OrderedChains

/-- Natural division is the floor in the article. The loss is subtracted in ℝ. -/
def FiniteBound (r : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ w k K : ℕ, 0 < w → 0 < k → k ≤ K →
    ((K / k : ℕ) : ℝ) * ((F w k : ℝ) - (r.choose (r / 2) : ℝ) * w) + w ≤ F w K

/-- Upper bound from a maximal disjoint collection. -/
def RankUpper (g : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → g k ≤ 2 * k

/-- Lower bound obtained from the complete layer. -/
def CompleteLayerLower (r : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ w k : ℕ, 0 < w → 0 < k → (k - 1) / (r - 1) + 1 ≤ F w k

/-- Monotonicity in the permitted number of chains, at positive ranks. -/
def BudgetMonotone (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ k w v : ℕ, 0 < k → 0 < w → w ≤ v → F w k ≤ F v k

/-- Rank zero has no effect on any limit at infinity. -/
noncomputable def ratio (g : ℕ → ℕ) (k : ℕ) : ℝ := (g k : ℝ) / k

noncomputable def fixedLimit (F : ℕ → ℕ → ℕ) (w : ℕ) : ℝ :=
  liminf (ratio (F w)) atTop

/-- The supremum ranges over positive budgets only. -/
noncomputable def commonLimit (F : ℕ → ℕ → ℕ) : ℝ :=
  ⨆ w : {w : ℕ // 0 < w}, fixedLimit F w

end OrderedChains
