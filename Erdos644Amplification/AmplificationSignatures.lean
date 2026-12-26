module

public import Erdos644Amplification.AmplificationCloning
public import Mathlib.Combinatorics.SetFamily.LYM

/-! Incidence signatures of a selected subfamily and their maximal enlargements. -/

@[expose] public section

namespace OrderedChains

section Signatures

variable {α : Type*} [DecidableEq α]

/-- The selected edges containing a vertex, indexed by the subtype of selected edges. -/
def signature (A : Finset (Finset α)) (x : α) : Finset A :=
  Finset.univ.filter fun E => x ∈ E.val

@[simp] theorem mem_signature {A : Finset (Finset α)} {x : α} {E : A} :
    E ∈ signature A x ↔ x ∈ E.val := by
  simp [signature]

/-- Observe signatures on the whole ground, including positions in none of the edges. -/
def observedSignatures (A : Finset (Finset α)) (V : Finset α) : Finset (Finset A) :=
  V.image (signature A)

omit [DecidableEq α] in
theorem exists_transversal_two_empty :
    ∃ T : Finset α, T.card ≤ 2 ∧ Transversal ∅ T :=
  ⟨∅, by simp, by simp [Transversal]⟩

/-- A one-point transversal gives a pair by repeating the same vertex. -/
theorem exists_transversal_two_iff {A : Finset (Finset α)} {V : Finset α}
    (hne : A.Nonempty) (hV : ∀ E ∈ A, E ⊆ V) :
    (∃ T : Finset α, T.card ≤ 2 ∧ Transversal A T) ↔
      ∃ S ∈ observedSignatures A V, ∃ U ∈ observedSignatures A V,
        S ∪ U = Finset.univ := by
  constructor
  · rintro ⟨T, hT, hhit⟩
    let B := T ∩ V
    have hB : B.card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hT
    have hBhit : Transversal A B := by
      intro E hE
      obtain ⟨x, hx, hxT⟩ := hhit E hE
      exact ⟨x, hx, Finset.mem_inter.mpr ⟨hxT, hV E hE hx⟩⟩
    obtain ⟨E, hE⟩ := hne
    obtain ⟨x, _, hx⟩ := hBhit E hE
    have pair : ∃ p ∈ B, ∃ q ∈ B, B ⊆ {p, q} := by
      by_cases h : B.card = 2
      · obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.mp h
        exact ⟨p, by simp [hpq], q, by simp [hpq], hpq.le⟩
      · have hone : B.card ≤ 1 := by omega
        exact ⟨x, hx, x, hx, fun z hz => by
          simpa using Finset.card_le_one.mp hone z hz x hx⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := pair
    refine ⟨signature A p, Finset.mem_image_of_mem _ (Finset.mem_inter.mp hp).2,
      signature A q, Finset.mem_image_of_mem _ (Finset.mem_inter.mp hq).2, ?_⟩
    apply Finset.eq_univ_of_forall
    intro E
    obtain ⟨z, hz, hzB⟩ := hBhit E.val E.property
    rcases Finset.mem_insert.mp (hpq hzB) with rfl | hzq
    · exact Finset.mem_union.mpr (Or.inl (mem_signature.mpr hz))
    · have heq := Finset.mem_singleton.mp hzq
      subst z
      exact Finset.mem_union.mpr (Or.inr (mem_signature.mpr hz))
  · rintro ⟨S, hS, U, hU, hcover⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨{p, q}, Finset.card_le_two, ?_⟩
    intro E hE
    have hi : (⟨E, hE⟩ : A) ∈ signature A p ∪ signature A q := by
      rw [hcover]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hi with hp | hq
    · exact ⟨p, mem_signature.mp hp, by simp⟩
    · exact ⟨q, mem_signature.mp hq, by simp⟩

/-- The inclusion-maximal signatures among those actually observed. -/
noncomputable def maximalSignatures (A : Finset (Finset α)) (V : Finset α) :
    Finset (Finset A) := by
  classical
  exact (observedSignatures A V).filter fun S =>
    ∀ U ∈ observedSignatures A V, S ⊆ U → U = S

theorem maximalSignatures_subset (A : Finset (Finset α)) (V : Finset α) :
    maximalSignatures A V ⊆ observedSignatures A V :=
  Finset.filter_subset _ _

theorem exists_maximalSignature {A : Finset (Finset α)} {V : Finset α}
    {S : Finset A} (hS : S ∈ observedSignatures A V) :
    ∃ U ∈ maximalSignatures A V, S ⊆ U := by
  classical
  let supersets := (observedSignatures A V).filter fun U => S ⊆ U
  have hne : supersets.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, fun _ h => h⟩⟩
  obtain ⟨U, hU, hmax⟩ := supersets.exists_max_image Finset.card hne
  obtain ⟨hUobs, hSU⟩ := Finset.mem_filter.mp hU
  refine ⟨U, Finset.mem_filter.mpr ⟨hUobs, ?_⟩, hSU⟩
  intro W hW hUW
  exact (Finset.eq_of_subset_of_card_le hUW
    (hmax W (Finset.mem_filter.mpr ⟨hW, hSU.trans hUW⟩))).symm

/-- A simultaneous enlargement on the ground, with empty labels off the ground. -/
noncomputable def enlargedSignature (A : Finset (Finset α)) (V : Finset α)
    (x : α) : Finset A :=
  if hx : x ∈ V then
    (exists_maximalSignature (Finset.mem_image_of_mem (signature A) hx)).choose
  else ∅

theorem enlargedSignature_spec {A : Finset (Finset α)} {V : Finset α} {x : α}
    (hx : x ∈ V) :
    enlargedSignature A V x ∈ maximalSignatures A V ∧
      signature A x ⊆ enlargedSignature A V x := by
  rw [enlargedSignature, dite_eq_left hx]
  exact (exists_maximalSignature (Finset.mem_image_of_mem (signature A) hx)).choose_spec

theorem maximalSignatures_nonempty {A : Finset (Finset α)} {V : Finset α}
    (hV : V.Nonempty) : (maximalSignatures A V).Nonempty := by
  obtain ⟨x, hx⟩ := hV
  exact ⟨enlargedSignature A V x, (enlargedSignature_spec hx).1⟩

theorem maximalSignatures_no_cover {A : Finset (Finset α)} {V : Finset α}
    (hne : A.Nonempty) (hV : ∀ E ∈ A, E ⊆ V)
    (hbad : ¬ ∃ T : Finset α, T.card ≤ 2 ∧ Transversal A T)
    {S U : Finset A} (hS : S ∈ maximalSignatures A V) (hU : U ∈ maximalSignatures A V) :
    S ∪ U ≠ Finset.univ := by
  intro hcover
  exact hbad ((exists_transversal_two_iff hne hV).mpr
    ⟨S, maximalSignatures_subset A V hS, U, maximalSignatures_subset A V hU, hcover⟩)

theorem enlargedSignatures_no_cover {A : Finset (Finset α)} {V : Finset α}
    (hne : A.Nonempty) (hV : ∀ E ∈ A, E ⊆ V)
    (hbad : ¬ ∃ T : Finset α, T.card ≤ 2 ∧ Transversal A T)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) :
    enlargedSignature A V x ∪ enlargedSignature A V y ≠ Finset.univ :=
  maximalSignatures_no_cover hne hV hbad
    (enlargedSignature_spec hx).1 (enlargedSignature_spec hy).1

theorem maximalSignatures_antichain (A : Finset (Finset α)) (V : Finset α) :
    IsAntichain (· ⊆ ·) (↑(maximalSignatures A V) : Set (Finset A)) := by
  classical
  intro S hS U hU hne hSU
  have hs : S ∈ maximalSignatures A V := hS
  have heq := (Finset.mem_filter.mp hs).2 U (maximalSignatures_subset A V hU) hSU
  exact hne heq.symm

theorem maximalSignatures_card_le {A : Finset (Finset α)} (V : Finset α)
    {r : ℕ} (ha : A.card ≤ r) :
    (maximalSignatures A V).card ≤ Nat.choose r (r / 2) := by
  calc
    _ ≤ Nat.choose A.card (A.card / 2) := by
      simpa only [Fintype.card_coe] using (maximalSignatures_antichain A V).sperner
    _ ≤ Nat.choose r (A.card / 2) := Nat.choose_mono _ ha
    _ ≤ Nat.choose r (r / 2) := Nat.choose_le_middle _ _

end Signatures

section PrefixCounts

open scoped BigOperators

variable {w : ℕ}

/-- The number of positions labelled by `S` in the first `L * j` positions of chain `i`. -/
noncomputable def signaturePrefixCount (A : Family w) (V : Edge w)
    (L : ℕ) (i : Fin w) (j : ℕ) (S : Finset A) : ℕ :=
  ((Finset.range (L * j)).filter fun x => enlargedSignature A V (i, x) = S).card

theorem signaturePrefixCount_mono (A : Family w) (V : Edge w)
    (L : ℕ) (i : Fin w) (S : Finset A) :
    Monotone fun j => signaturePrefixCount A V L i j S := by
  intro j j' hj
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hpos, hlabel⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Finset.range_mono (Nat.mul_le_mul_left L hj) hpos, hlabel⟩

theorem sum_signaturePrefixCount (A : Family w) {len : Fin w → ℕ}
    {C L : ℕ} (i : Fin w) {j : ℕ} (hj : j ≤ len i - C) :
    ∑ S ∈ maximalSignatures A (ground (expandedLengths len C L)),
      signaturePrefixCount A (ground (expandedLengths len C L)) L i j S = j * L := by
  let V := ground (expandedLengths len C L)
  have hmap : (↑(Finset.range (L * j)) : Set ℕ).MapsTo
      (fun x => enlargedSignature A V (i, x)) (↑(maximalSignatures A V)) := by
    intro x hx
    have hpos : x < L * j := Finset.mem_range.mp hx
    have hxV : (i, x) ∈ V := mem_ground.mpr
      (hpos.trans_le (Nat.mul_le_mul_left L hj))
    exact (enlargedSignature_spec hxV).1
  change (∑ S ∈ maximalSignatures A V, signaturePrefixCount A V L i j S) = j * L
  simp only [signaturePrefixCount, ← Finset.card_eq_sum_card_fiberwise hmap,
    Finset.card_range, Nat.mul_comm]

theorem sum_signaturePrefixCount_toList (A : Family w) {len : Fin w → ℕ}
    {C L : ℕ} (i : Fin w) {j : ℕ} (hj : j ≤ len i - C) :
    ((maximalSignatures A (ground (expandedLengths len C L))).toList.map
      (signaturePrefixCount A (ground (expandedLengths len C L)) L i j)).sum =
        j * L := by
  let I := maximalSignatures A (ground (expandedLengths len C L))
  rw [← sum_signaturePrefixCount A (C := C) i hj]
  change (I.toList.map _).sum = ∑ S ∈ I, _
  rw [← List.sum_toFinset _ I.nodup_toList, Finset.toList_toFinset]

end PrefixCounts

end OrderedChains

#print axioms OrderedChains.signature
#print axioms OrderedChains.mem_signature
#print axioms OrderedChains.observedSignatures
#print axioms OrderedChains.exists_transversal_two_empty
#print axioms OrderedChains.exists_transversal_two_iff
#print axioms OrderedChains.maximalSignatures
#print axioms OrderedChains.maximalSignatures_subset
#print axioms OrderedChains.exists_maximalSignature
#print axioms OrderedChains.enlargedSignature
#print axioms OrderedChains.enlargedSignature_spec
#print axioms OrderedChains.maximalSignatures_nonempty
#print axioms OrderedChains.maximalSignatures_no_cover
#print axioms OrderedChains.enlargedSignatures_no_cover
#print axioms OrderedChains.maximalSignatures_antichain
#print axioms OrderedChains.maximalSignatures_card_le

#print axioms OrderedChains.signaturePrefixCount
#print axioms OrderedChains.signaturePrefixCount_mono
#print axioms OrderedChains.sum_signaturePrefixCount
#print axioms OrderedChains.sum_signaturePrefixCount_toList
