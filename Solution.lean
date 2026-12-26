module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Data.Nat.Choose.Basic
import Erdos644Amplification.AmplificationExtremal

/-! Proofs of the five statements in Challenge. -/

open Filter
open scoped Topology

@[expose] public section

namespace PalomarErdos644

/-- A chain index together with a zero-based position on that chain. -/
abbrev Vertex (w : ℕ) := Fin w × ℕ
/-- A finite set of vertices on the indexed chains. -/
abbrev Edge (w : ℕ) := Finset (Vertex w)
/-- A finite family of edges on the indexed chains. -/
abbrev Family (w : ℕ) := Finset (Edge w)

/-- The finite ground set for the specified chain lengths. -/
def ground {w : ℕ} (len : Fin w → ℕ) : Edge w :=
  Finset.univ.biUnion fun i => (Finset.range (len i)).image fun x => (i, x)

section Transversals

variable {α : Type*} [DecidableEq α]

/-- A set of vertices meeting every edge of the family. -/
def Transversal (H : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ E ∈ H, ∃ x ∈ E, x ∈ T

/-- Every subfamily of at most `r` edges is hit by at most two vertices. -/
def Local (r : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ A ⊆ H, A.card ≤ r → ∃ T : Finset α, T.card ≤ 2 ∧ Transversal A T

/-- Every edge in the family contains a vertex. -/
def HasNoEmptyEdge (H : Finset (Finset α)) : Prop :=
  ∀ E ∈ H, E.Nonempty

theorem exists_transversal {H : Finset (Finset α)} (h : HasNoEmptyEdge H) :
    ∃ n : ℕ, ∃ T : Finset α, T.card = n ∧ Transversal H T := by
  refine ⟨(H.biUnion id).card, H.biUnion id, rfl, ?_⟩
  intro E hE
  obtain ⟨x, hx⟩ := h E hE
  exact ⟨x, hx, Finset.mem_biUnion.mpr ⟨E, hE, hx⟩⟩

/-- Minimum over finite hitting sets. It agrees with the minimum in any
finite ground set containing the edges. -/
noncomputable def tau (H : Finset (Finset α)) (h : HasNoEmptyEdge H) : ℕ := by
  classical
  exact Nat.find (exists_transversal h)

end Transversals

/-- Closure under a single replacement by an unused earlier vertex in the
same chain. Quantifying over single replacements is the article's definition. -/
def Shifted {w : ℕ} (H : Family w) : Prop :=
  ∀ E ∈ H, ∀ i x y, (i, x) ∈ E → (i, y) ∉ E → y < x →
    insert (i, y) (E.erase (i, x)) ∈ H

/-- Empty chains are allowed, so w is an upper bound on the number of chains. -/
structure Admissible (r w k : ℕ) where
  len : Fin w → ℕ
  edges : Family w
  nonempty : edges.Nonempty
  rank_pos : 0 < k
  uniform : ∀ E ∈ edges, E.card = k
  inside : ∀ E ∈ edges, E ⊆ ground len
  shifted : Shifted edges
  local_property : Local r edges

theorem Admissible.noEmptyEdge {r w k : ℕ} (H : Admissible r w k) :
    HasNoEmptyEdge H.edges :=
  fun E hE => Finset.card_pos.mp ((H.uniform E hE).symm ▸ H.rank_pos)

/-- The minimum size of a transversal of an admissible family. -/
noncomputable def Admissible.transversalNumber {r w k : ℕ} (H : Admissible r w k) : ℕ :=
  tau H.edges H.noEmptyEdge

/-- The possible transversal numbers in the range [0,2k]. For r ≥ 3 the
uniform upper bound shows that the filter includes every realized value. -/
noncomputable def extremalValues (r w k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * k + 1)).filter
    (fun t => ∃ H : Admissible r w k, H.transversalNumber = t)

/-- The F argument of the analytic stage, with r fixed. -/
noncomputable def Fw (r w k : ℕ) : ℕ := (extremalValues r w k).sup id

/-- Finite uniform families without a chain or shifting requirement.
The labels `Vertex v` can represent any finite ground set by putting each
vertex on a distinct chain. -/
structure Unrestricted (r v k : ℕ) where
  edges : Family v
  nonempty : edges.Nonempty
  rank_pos : 0 < k
  uniform : ∀ E ∈ edges, E.card = k
  local_property : Local r edges

theorem Unrestricted.noEmptyEdge {r v k : ℕ} (H : Unrestricted r v k) :
    HasNoEmptyEdge H.edges :=
  fun E hE => Finset.card_pos.mp ((H.uniform E hE).symm ▸ H.rank_pos)

/-- The minimum size of a transversal of an unrestricted family. -/
noncomputable def Unrestricted.transversalNumber {r v k : ℕ} (H : Unrestricted r v k) : ℕ :=
  tau H.edges H.noEmptyEdge

/-- Realized unrestricted transversal numbers in the range from zero to twice the rank. -/
noncomputable def unrestrictedValues (r k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * k + 1)).filter
    (fun t => ∃ v, ∃ H : Unrestricted r v k, H.transversalNumber = t)

/-- The unrestricted maximum of the article, at positive ranks and r ≥ 3. -/
noncomputable def unrestrictedF (r k : ℕ) : ℕ := (unrestrictedValues r k).sup id

/-- Rank zero has no effect on any limit at infinity. -/
noncomputable def ratio (g : ℕ → ℕ) (k : ℕ) : ℝ := (g k : ℝ) / k

/-- The lower limit of the normalized extremal function at chain budget `w`. -/
noncomputable def fixedLimit (F : ℕ → ℕ → ℕ) (w : ℕ) : ℝ :=
  liminf (ratio (F w)) atTop

/-- The supremum ranges over positive budgets only. -/
noncomputable def commonLimit (F : ℕ → ℕ → ℕ) : ℝ :=
  ⨆ w : {w : ℕ // 0 < w}, fixedLimit F w

private def Admissible.toAudited {r w k : ℕ} (H : Admissible r w k) :
    OrderedChains.Admissible r w k :=
  ⟨H.len, H.edges, H.nonempty, H.rank_pos, H.uniform, H.inside, H.shifted, H.local_property⟩

private def Admissible.ofAudited {r w k : ℕ} (H : OrderedChains.Admissible r w k) :
    Admissible r w k :=
  ⟨H.len, H.edges, H.nonempty, H.rank_pos, H.uniform, H.inside, H.shifted, H.local_property⟩

private def Unrestricted.toAudited {r v k : ℕ} (H : Unrestricted r v k) :
    OrderedChains.Unrestricted r v k :=
  ⟨H.edges, H.nonempty, H.rank_pos, H.uniform, H.local_property⟩

private def Unrestricted.ofAudited {r v k : ℕ} (H : OrderedChains.Unrestricted r v k) :
    Unrestricted r v k :=
  ⟨H.edges, H.nonempty, H.rank_pos, H.uniform, H.local_property⟩

private theorem Fw_eq (r : ℕ) : Fw r = OrderedChains.Fw r := by
  classical
  funext w k
  have values : extremalValues r w k = OrderedChains.extremalValues r w k := by
    ext t
    simp only [extremalValues, OrderedChains.extremalValues, Finset.mem_filter]
    constructor
    · rintro ⟨ht, H, hH⟩
      exact ⟨ht, H.toAudited, hH⟩
    · rintro ⟨ht, H, hH⟩
      exact ⟨ht, Admissible.ofAudited H, hH⟩
  rw [Fw, OrderedChains.Fw, values]

private theorem unrestrictedF_eq (r : ℕ) : unrestrictedF r = OrderedChains.unrestrictedF r := by
  classical
  funext k
  unfold unrestrictedF OrderedChains.unrestrictedF
  congr 1
  ext t
  simp only [unrestrictedValues, OrderedChains.unrestrictedValues, Finset.mem_filter]
  constructor
  · rintro ⟨ht, v, H, hH⟩
    exact ⟨ht, v, H.toAudited, hH⟩
  · rintro ⟨ht, v, H, hH⟩
    exact ⟨ht, v, Unrestricted.ofAudited H, hH⟩

/-- Theorem 1. Amplification at every positive integer scale, with signed loss. -/
theorem amplification {r w k L : ℕ} (_hr : 3 ≤ r) (H : Admissible r w k)
    (hL : 0 < L) (ht : (Nat.choose r (r / 2) - 1) * w < H.transversalNumber) :
    ∃ G : Admissible r w (L * k),
      (L : ℤ) * ((H.transversalNumber : ℤ) - (Nat.choose r (r / 2) : ℤ) * w) + w ≤
        (G.transversalNumber : ℤ) := by
  refine ⟨Admissible.ofAudited (H.toAudited.amplify hL ht), ?_⟩
  exact H.toAudited.amplify_transversalNumber_ge hL ht

/-- Lemma 2. Rank padding preserves the transversal number. -/
theorem rank_padding {r w q K : ℕ} (H : Admissible r w q) (hK : q ≤ K) :
    ∃ G : Admissible r w K, G.transversalNumber = H.transversalNumber := by
  obtain ⟨G, hG⟩ := OrderedChains.rank_padding H.toAudited hK
  exact ⟨Admissible.ofAudited G, hG⟩

/-- Theorem 3, fixed budget. The normalized maximum converges to a positive limit. -/
theorem tendsto_fixed_positive {r w : ℕ} (hr : 3 ≤ r) (hw : 0 < w) :
    Tendsto (ratio (Fw r w)) atTop (𝓝 (fixedLimit (Fw r) w)) ∧
      0 < fixedLimit (Fw r) w := by
  rw [Fw_eq]
  exact ⟨OrderedChains.Fw_tendsto_fixed hr hw, OrderedChains.Fw_fixedLimit_pos hr hw⟩

/-- Theorem 3, diverging sublinear budget. -/
theorem tendsto_growing {r : ℕ} (hr : 3 ≤ r) (W : ℕ → ℕ)
    (hpos : ∀ k, 0 < k → 0 < W k) (hdiv : Tendsto W atTop atTop)
    (hsub : Tendsto (ratio W) atTop (𝓝 0)) :
    Tendsto (fun k => ratio (Fw r (W k)) k) atTop (𝓝 (commonLimit (Fw r))) := by
  rw [Fw_eq]
  exact OrderedChains.Fw_tendsto_growing hr W hpos hdiv hsub

/-- Corollary 4 for the unrestricted maximum. The admissible families
are supplied at each positive rank of the witnessing sequence. -/
theorem tendsto_unrestricted_conditional {r : ℕ} (hr : 3 ≤ r) (K W : ℕ → ℕ)
    (H : ∀ j, 0 < K j → Admissible r (W j) (K j))
    (hK : Tendsto K atTop atTop)
    (hsub : Tendsto (fun j => (W j : ℝ) / (K j : ℝ)) atTop (𝓝 0))
    (hnear : Tendsto
      (fun j => if hk : 0 < K j then ((H j hk).transversalNumber : ℝ) / (K j : ℝ) else 0)
      atTop (𝓝 (limsup (ratio (unrestrictedF r)) atTop))) :
    Tendsto (ratio (unrestrictedF r)) atTop (𝓝 (commonLimit (Fw r))) := by
  rw [unrestrictedF_eq] at hnear ⊢
  rw [Fw_eq]
  exact OrderedChains.Fw_tendsto_unrestricted hr K W (fun j hj => (H j hj).toAudited)
    hK hsub hnear

end PalomarErdos644

#print axioms PalomarErdos644.Vertex
#print axioms PalomarErdos644.Edge
#print axioms PalomarErdos644.Family
#print axioms PalomarErdos644.ground
#print axioms PalomarErdos644.Transversal
#print axioms PalomarErdos644.Local
#print axioms PalomarErdos644.HasNoEmptyEdge
#print axioms PalomarErdos644.Shifted
#print axioms PalomarErdos644.Admissible
#print axioms PalomarErdos644.tau
#print axioms PalomarErdos644.Admissible.transversalNumber
#print axioms PalomarErdos644.Fw
#print axioms PalomarErdos644.Unrestricted
#print axioms PalomarErdos644.Unrestricted.transversalNumber
#print axioms PalomarErdos644.unrestrictedF
#print axioms PalomarErdos644.ratio
#print axioms PalomarErdos644.fixedLimit
#print axioms PalomarErdos644.commonLimit
#print axioms PalomarErdos644.amplification
#print axioms PalomarErdos644.rank_padding
#print axioms PalomarErdos644.tendsto_fixed_positive
#print axioms PalomarErdos644.tendsto_growing
#print axioms PalomarErdos644.tendsto_unrestricted_conditional
#print axioms PalomarErdos644.extremalValues
#print axioms PalomarErdos644.unrestrictedValues
#print axioms PalomarErdos644.Fw_eq
#print axioms PalomarErdos644.unrestrictedF_eq
