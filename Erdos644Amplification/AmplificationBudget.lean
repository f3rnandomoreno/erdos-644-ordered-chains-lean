module

public import Erdos644Amplification.AmplificationCombinatorics
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Preimage

@[expose] public section

namespace OrderedChains

def budgetVertex {w v : ℕ} (h : w ≤ v) : Vertex w ↪ Vertex v :=
  (Fin.castLEEmb h).prodMap (Function.Embedding.refl ℕ)

theorem local_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {H : Finset (Finset α)} (e : α ↪ β) (hH : Local r H) :
    Local r (H.map (Finset.mapEmbedding e).toEmbedding) := by
  let f := (Finset.mapEmbedding e).toEmbedding
  intro A hA hr
  let B := A.preimage f f.injective.injOn
  have hBA : B.map f = A := by
    ext E
    constructor
    · intro hE
      obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
      exact Finset.mem_preimage.mp hD
    · intro hE
      obtain ⟨D, _, rfl⟩ := Finset.mem_map.mp (hA hE)
      exact Finset.mem_map.mpr ⟨D, Finset.mem_preimage.mpr hE, rfl⟩
  have hBH : B ⊆ H := by
    intro D hD
    exact (Finset.mem_map' f).mp (hA (Finset.mem_preimage.mp hD))
  have hcard : B.card = A.card := by rw [← hBA, Finset.card_map]
  obtain ⟨T, hc, hT⟩ := hH B hBH (hcard ▸ hr)
  refine ⟨T.map e, by simpa using hc, ?_⟩
  intro E hE
  rw [← hBA] at hE
  obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
  obtain ⟨x, hxD, hxT⟩ := hT D hD
  exact ⟨e x, Finset.mem_map.mpr ⟨x, hxD, rfl⟩, Finset.mem_map.mpr ⟨x, hxT, rfl⟩⟩

/-- Keep each original chain and give every additional chain length zero. -/
noncomputable def Admissible.embedBudget {r w v k : ℕ} (H : Admissible r w k)
    (h : w ≤ v) : Admissible r v k := by
  let e := budgetVertex h
  let f := (Finset.mapEmbedding e).toEmbedding
  let len (i : Fin v) := if hi : i.val < w then H.len ⟨i.val, hi⟩ else 0
  have hlen (i : Fin w) : len (Fin.castLE h i) = H.len i := by
    simp [len, i.isLt]
  refine ⟨len, H.edges.map f, H.nonempty.map, H.rank_pos, ?_, ?_, ?_,
    local_map e H.local_property⟩
  · intro E hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
    exact (Finset.card_map e).trans (H.uniform D hD)
  · intro E hE p hp
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
    change p ∈ D.map e at hp
    obtain ⟨⟨i, x⟩, hx, rfl⟩ := Finset.mem_map.mp hp
    apply mem_ground.mpr
    change x < len (Fin.castLE h i)
    rw [hlen]
    exact mem_ground.mp (H.inside D hD hx)
  · intro E hE i x y hx hy hyx
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
    change (i, x) ∈ D.map e at hx
    obtain ⟨⟨j, z⟩, hz, he⟩ := Finset.mem_map.mp hx
    change (Fin.castLE h j, z) = (i, x) at he
    cases he
    have hyD : (j, y) ∉ D := fun hy' => hy (Finset.mem_map.mpr ⟨_, hy', rfl⟩)
    have hshift := H.shifted D hD j x y hz hyD hyx
    apply Finset.mem_map.mpr
    refine ⟨_, hshift, ?_⟩
    change (insert (j, y) (D.erase (j, x))).map e = _
    rw [Finset.map_insert, Finset.map_erase]
    rfl

theorem Admissible.transversalNumber_le_embedBudget {r w v k : ℕ}
    (H : Admissible r w k) (h : w ≤ v) :
    H.transversalNumber ≤ (H.embedBudget h).transversalNumber := by
  let e := budgetVertex h
  let f := (Finset.mapEmbedding e).toEmbedding
  obtain ⟨T, hcard, hT⟩ := exists_minimum (H.embedBudget h).noEmptyEdge
  let S := T.preimage e e.injective.injOn
  have hST : S.map e ⊆ T := Finset.map_subset_iff_subset_preimage.mpr Finset.Subset.rfl
  have hS : Transversal H.edges S := by
    intro D hD
    have hm : D.map e ∈ (H.embedBudget h).edges :=
      Finset.mem_map.mpr ⟨D, hD, show f D = D.map e from rfl⟩
    obtain ⟨x, hxD, hxT⟩ := hT _ hm
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_map.mp hxD
    exact ⟨y, hyD, Finset.mem_preimage.mpr hxT⟩
  calc
    H.transversalNumber ≤ S.card := tau_le hS
    _ = (S.map e).card := (Finset.card_map e).symm
    _ ≤ T.card := Finset.card_le_card hST
    _ = (H.embedBudget h).transversalNumber := hcard

end OrderedChains

#print axioms OrderedChains.Admissible.embedBudget
#print axioms OrderedChains.Admissible.transversalNumber_le_embedBudget
