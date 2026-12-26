module

public import Erdos644Amplification.AmplificationCombinatorics

@[expose] public section

namespace OrderedChains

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

noncomputable def Unrestricted.transversalNumber {r v k : ℕ} (H : Unrestricted r v k) : ℕ :=
  tau H.edges H.noEmptyEdge

noncomputable def unrestrictedValues (r k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * k + 1)).filter
    (fun t => ∃ v, ∃ H : Unrestricted r v k, H.transversalNumber = t)

/-- The unrestricted maximum of the article, at positive ranks and r ≥ 3. -/
noncomputable def unrestrictedF (r k : ℕ) : ℕ := (unrestrictedValues r k).sup id

private theorem unrestricted_mem {r v k : ℕ} (hr : 3 ≤ r) (H : Unrestricted r v k) :
    H.transversalNumber ∈ unrestrictedValues r k := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (tau_le_two_rank H.nonempty H.uniform H.local_property hr)), v, H, rfl⟩

theorem le_unrestrictedF {r v k : ℕ} (hr : 3 ≤ r) (H : Unrestricted r v k) :
    H.transversalNumber ≤ unrestrictedF r k :=
  Finset.le_sup (f := id) (unrestricted_mem hr H)

theorem unrestrictedF_realized {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    ∃ v, ∃ H : Unrestricted r v k, H.transversalNumber = unrestrictedF r k := by
  classical
  obtain ⟨H⟩ := admissible_nonempty (r := r) (w := 1) (by decide) hk
  let G : Unrestricted r 1 k := ⟨H.edges, H.nonempty, hk, H.uniform, H.local_property⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup _
    ⟨G.transversalNumber, unrestricted_mem hr G⟩ id
  obtain ⟨v, J, hJ⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨v, J, hJ.trans heq.symm⟩

theorem unrestrictedF_le_two_rank {r k : ℕ} : unrestrictedF r k ≤ 2 * k := by
  classical
  apply Finset.sup_le
  intro t ht
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)

theorem Fw_le_unrestrictedF {r w k : ℕ} (hr : 3 ≤ r) (hw : 0 < w) (hk : 0 < k) :
    Fw r w k ≤ unrestrictedF r k := by
  obtain ⟨H, hH⟩ := Fw_realized hr hw hk
  let G : Unrestricted r w k := ⟨H.edges, H.nonempty, hk, H.uniform, H.local_property⟩
  rw [← hH]
  exact le_unrestrictedF hr G

end OrderedChains

#print axioms OrderedChains.Unrestricted
#print axioms OrderedChains.Unrestricted.noEmptyEdge
#print axioms OrderedChains.Unrestricted.transversalNumber
#print axioms OrderedChains.unrestrictedF
#print axioms OrderedChains.unrestrictedF_realized
#print axioms OrderedChains.unrestrictedF_le_two_rank
#print axioms OrderedChains.Fw_le_unrestrictedF
#print axioms OrderedChains.le_unrestrictedF
