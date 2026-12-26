module

public import Erdos644Amplification.AmplificationSignatures
public import Mathlib.Tactic.Ring

/-! The prefix-rounding construction preserves the local transversal property. -/

@[expose] public section

namespace OrderedChains

open scoped BigOperators

variable {w : ℕ}

/-- Assign a word of maximal signatures to each chain. Unused positions can carry
the empty signature. -/
theorem exists_chainSignatureWords (A : Family w) (len : Fin w → ℕ) {C L : ℕ}
    (hL : 0 < L)
    (hC : (maximalSignatures A (ground (expandedLengths len C L))).card - 1 ≤ C) :
    ∃ word : Fin w → List (Finset A),
      (∀ i, (word i).length ≤ len i) ∧
      (∀ i, ∀ S ∈ word i, S ∈ maximalSignatures A (ground (expandedLengths len C L))) ∧
      ∀ i j, j ≤ len i - C →
        ∀ S ∈ maximalSignatures A (ground (expandedLengths len C L)),
          ChainPrefixes.up L
            (signaturePrefixCount A (ground (expandedLengths len C L)) L i j S) ≤
            ((word i).take (C + j)).count S := by
  let V := ground (expandedLengths len C L)
  let I := maximalSignatures A V
  have hw (i : Fin w) : ∃ word : List (Finset A),
      word.length ≤ len i ∧ (∀ S ∈ word, S ∈ I) ∧
      ∀ j, j ≤ len i - C → ∀ S ∈ I,
        ChainPrefixes.up L (signaturePrefixCount A V L i j S) ≤
          (word.take (C + j)).count S := by
    by_cases hi : C ≤ len i
    · by_cases hm : 0 < I.card
      · obtain ⟨word, hsub, hlen, hcount⟩ :=
          ChainPrefixes.label_chain (d := len i - C) (C := C) hL I.nodup_toList
            (by simpa using hm) (by simpa using hC)
            (fun _ hj => sum_signaturePrefixCount_toList A i hj)
            (fun j _ S _ => signaturePrefixCount_mono A V L i S (Nat.le_succ j))
        exact ⟨word, hlen.trans (by omega),
          fun S hS => Finset.mem_toList.mp (hsub hS),
          fun j hj S hS => by
            simpa [Nat.add_comm] using (hcount j hj S (Finset.mem_toList.mpr hS))⟩
      · refine ⟨[], by simp, by simp, ?_⟩
        intro j hj S hS
        exact (hm (Finset.card_pos.mpr ⟨S, hS⟩)).elim
    · refine ⟨[], by simp, by simp, ?_⟩
      intro j hj S hS
      have hj0 : j = 0 := by omega
      subst j
      apply (ChainPrefixes.up_le_iff hL).mpr
      simp [signaturePrefixCount]
  choose word hlen hmem hcount using hw
  exact ⟨word, hlen, hmem, hcount⟩

/-- The assigned positions of a row. Positions beyond the word have the empty
signature. -/
def assignedRow {A : Family w} (len : Fin w → ℕ)
    (word : Fin w → List (Finset A)) (a : A) : Edge w :=
  (ground len).filter fun v => a ∈ ((word v.1)[v.2]?).getD ∅

theorem assignedRows_no_transversal_two {A : Family w} {V : Edge w} {len : Fin w → ℕ}
    {word : Fin w → List (Finset A)}
    (hword : ∀ i, ∀ S ∈ word i, S ∈ maximalSignatures A V)
    (hbad : ¬ ∃ T : Edge w, T.card ≤ 2 ∧ Transversal A T) :
    ¬ ∃ T : Edge w, T.card ≤ 2 ∧ Transversal (A.attach.image (assignedRow len word)) T := by
  classical
  rintro ⟨T, hT, hhit⟩
  let label (v : Vertex w) := ((word v.1)[v.2]?).getD (∅ : Finset A)
  let U := T.filter fun v => (label v).Nonempty
  have hobs (v : U) : ∃ y, signature A y = label v.val := by
    have hv := (Finset.mem_filter.mp v.property).2
    have hmem : label v.val ∈ word v.val.1 := by
      by_cases h : v.val.2 < (word v.val.1).length
      · simp [label, List.getElem?_eq_getElem h]
      · simp [label, List.getElem?_eq_none (Nat.le_of_not_gt h)] at hv
    exact (Finset.mem_image.mp (maximalSignatures_subset A V (hword _ _ hmem))).imp
      fun _ h => h.2
  choose witness hwitness using hobs
  refine hbad ⟨U.attach.image witness, ?_, ?_⟩
  · exact (Finset.card_image_le.trans_eq Finset.card_attach).trans
      ((Finset.card_filter_le _ _).trans hT)
  · intro E hE
    let a : A := ⟨E, hE⟩
    obtain ⟨v, hv, hvT⟩ := hhit (assignedRow len word a)
      (Finset.mem_image_of_mem _ (Finset.mem_attach A a))
    have ha : a ∈ label v := (Finset.mem_filter.mp hv).2
    let u : U := ⟨v, Finset.mem_filter.mpr ⟨hvT, ⟨a, ha⟩⟩⟩
    exact ⟨witness u, mem_signature.mp (hwitness u ▸ ha),
      Finset.mem_image_of_mem _ (Finset.mem_attach U u)⟩

/-- In a cloned prefix, the enlarged signatures containing the row account
for at least the number of incidences of the row itself. -/
theorem prefixCount_le_signatureSum {A : Family w} {len : Fin w → ℕ}
    {C L : ℕ} (a : A) (ha : a.val ⊆ ground (expandedLengths len C L))
    (i : Fin w) {j : ℕ} (hj : j ≤ len i - C) :
    prefixCount a.val i (L * j) ≤
      ∑ S ∈ (maximalSignatures A (ground (expandedLengths len C L))).filter
          (fun S => a ∈ S),
        signaturePrefixCount A (ground (expandedLengths len C L)) L i j S := by
  let V := ground (expandedLengths len C L)
  let I := (maximalSignatures A V).filter fun S => a ∈ S
  let J := (Finset.range (L * j)).filter fun x => a ∈ enlargedSignature A V (i, x)
  have hmap : (↑J : Set ℕ).MapsTo (fun x => enlargedSignature A V (i, x)) (↑I) := by
    intro x hx
    obtain ⟨hx, hrow⟩ := Finset.mem_filter.mp (show x ∈ J from hx)
    have hxV : (i, x) ∈ V := mem_ground.mpr
      ((Finset.mem_range.mp hx).trans_le (Nat.mul_le_mul_left L hj))
    exact Finset.mem_filter.mpr ⟨(enlargedSignature_spec hxV).1, hrow⟩
  have hJ : J.card ≤ ∑ S ∈ I, signaturePrefixCount A V L i j S := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_le_sum
    intro S hS
    exact Finset.card_le_card fun x hx => by
      obtain ⟨hxJ, heq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxJ).1, heq⟩
  apply le_trans _ hJ
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro v hv
    obtain ⟨hvA, rfl, hvp⟩ := Finset.mem_filter.mp (show v ∈ prefixPart a.val i (L * j) from hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvp,
      (enlargedSignature_spec (ha hvA)).2 (mem_signature.mpr hvA)⟩
  · intro v hv u hu heq
    exact Prod.ext ((Finset.mem_filter.mp hv).2.1.trans
      (Finset.mem_filter.mp hu).2.1.symm) heq

private theorem assignedRow_prefixCount_eq_countP {A : Family w} {len : Fin w → ℕ}
    {word : Fin w → List (Finset A)} (a : A) (i : Fin w) (n : ℕ)
    (hlen : (word i).length ≤ len i) :
    prefixCount (assignedRow len word a) i n =
      ((word i).take n).countP (fun S => a ∈ S) := by
  let p := (word i).take n
  let label (x : ℕ) := ((word i)[x]?).getD (∅ : Finset A)
  let emb : ℕ ↪ Vertex w := ⟨fun x => (i, x), fun _ _ h => congrArg Prod.snd h⟩
  have heq : prefixPart (assignedRow len word a) i n =
      ((Finset.range p.length).filter (fun x => a ∈ label x)).map emb := by
    ext ⟨b, x⟩
    simp only [prefixPart, assignedRow, Finset.mem_filter, mem_ground,
      Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨⟨hxlen, ha⟩, rfl, hxn⟩
      have hxword : x < (word b).length := by
        by_contra hn
        simp [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at ha
      exact ⟨x, ⟨by simpa [p, List.length_take] using ⟨hxn, hxword⟩, ha⟩, rfl⟩
    · rintro ⟨y, ⟨hy, ha⟩, h⟩
      change (i, y) = (b, x) at h
      cases h
      have hy' : x < n ∧ x < (word i).length := by
        simpa [p, List.length_take] using hy
      exact ⟨⟨hy'.2.trans_le hlen, ha⟩, rfl, hy'.1⟩
  have hp : (List.range p.length).map label = p := by
    apply List.ext_getElem
    · simp
    · intro x hx hx'
      simp only [List.getElem_map, List.getElem_range]
      have h : x < (word i).length := (by
        simpa [p, List.length_take] using hx' : x < n ∧ x < (word i).length).2
      simp [label, List.getElem?_eq_getElem h, p]
  rw [prefixCount, heq, Finset.card_map, ← List.toFinset_range,
    List.Nodup.card_eq_countP List.nodup_range]
  change _ = p.countP (fun S => decide (a ∈ S))
  calc
    _ = ((List.range p.length).map label).countP (fun S => decide (a ∈ S)) := by
      simp only [List.countP_map, Function.comp_def]
    _ = _ := congrArg (List.countP (fun S => decide (a ∈ S))) hp

private theorem prefixCount_at_min {E : Edge w} {len : Fin w → ℕ}
    (hV : E ⊆ ground len) (i : Fin w) (n : ℕ) :
    prefixCount E i n = prefixCount E i (min n (len i)) := by
  unfold prefixCount
  congr 1
  ext ⟨b, x⟩
  simp only [prefixPart, Finset.mem_filter, Nat.lt_min]
  exact ⟨fun ⟨hx, hbi, hxn⟩ => ⟨hx, hbi, hxn, hbi ▸ mem_ground.mp (hV hx)⟩,
    fun ⟨hx, hbi, hxn, _⟩ => ⟨hx, hbi, hxn⟩⟩

/-- Each assigned row meets every prefix demand of an original seed for that
row, including prefixes outside the surviving chains. -/
theorem seed_prefixCount_le_assignedRow {A H : Family w} {len : Fin w → ℕ}
    {C L : ℕ} (hL : 0 < L) {word : Fin w → List (Finset A)}
    (hlen : ∀ i, (word i).length ≤ len i)
    (hword : ∀ i, ∀ S ∈ word i,
      S ∈ maximalSignatures A (ground (expandedLengths len C L))) (a : A)
    (ha : a.val ⊆ ground (expandedLengths len C L))
    (hcap : ∀ i j, j ≤ len i - C →
      ∀ S ∈ maximalSignatures A (ground (expandedLengths len C L)),
        ChainPrefixes.up L
          (signaturePrefixCount A (ground (expandedLengths len C L)) L i j S) ≤
          ((word i).take (C + j)).count S)
    {E : Edge w} (hE : E ∈ residualFamily H C) (hEV : E ⊆ ground len)
    (hdom : PrefixDominates a.val (cloneEdge C L E)) (i : Fin w) (n : ℕ) :
    prefixCount E i n ≤ prefixCount (assignedRow len word a) i n := by
  have hrowV : assignedRow len word a ⊆ ground len := Finset.filter_subset _ _
  rw [prefixCount_at_min hEV i n, prefixCount_at_min hrowV i n]
  let b := min n (len i)
  change prefixCount E i b ≤ prefixCount (assignedRow len word a) i b
  by_cases hb : b ≤ C
  · rw [residualFamily_prefixCount_zero hE i hb]
    exact Nat.zero_le _
  · let j := b - C
    have hj : j ≤ len i - C := Nat.sub_le_sub_right (min_le_right _ _) _
    have hb' : C + j = b := by dsimp [j]; omega
    let V := ground (expandedLengths len C L)
    let I := (maximalSignatures A V).filter fun S => a ∈ S
    let p := (word i).take b
    have hseed : L * prefixCount E i b ≤ ∑ S ∈ I, signaturePrefixCount A V L i j S := by
      rw [← hb', ← prefixCount_cloneEdge (mem_residualFamily.mp hE).2]
      exact (hdom.2 i (L * j)).trans (prefixCount_le_signatureSum a ha i hj)
    have hdem := ChainPrefixes.row_demand hL I.toList (signaturePrefixCount A V L i j) p
      (fun S hS => by
        have h := hcap i j hj S (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).1
        simpa only [hb'] using h)
      (by rwa [← List.sum_toFinset _ I.nodup_toList, Finset.toList_toFinset])
    rw [← List.sum_toFinset _ I.nodup_toList, Finset.toList_toFinset] at hdem
    rw [assignedRow_prefixCount_eq_countP a i b (hlen i)]
    apply hdem.trans
    have hsub : p.toFinset.filter (fun S => a ∈ S) ⊆ I := by
      intro S hS
      obtain ⟨hs, haS⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hword i S (List.mem_of_mem_take
        (List.mem_toFinset.mp hs)), haS⟩
    rw [← Finset.sum_filter_count_eq_countP (fun S => a ∈ S) p]
    exact le_of_eq (Finset.sum_subset hsub (fun S hSI hs => List.count_eq_zero.mpr
      (fun hp => hs (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, (Finset.mem_filter.mp hSI).2⟩)))).symm

/-- The expanded dominance closure preserves the local size-two transversal
property with the reserve from the middle binomial coefficient. -/
theorem expandedFamily_local {r w k : ℕ} (H : Admissible r w k) {L : ℕ}
    (hL : 0 < L) :
    Local r (expandedFamily H.edges H.len (Nat.choose r (r / 2) - 1) L k) := by
  classical
  let C := Nat.choose r (r / 2) - 1
  let V := ground (expandedLengths H.len C L)
  intro A hA hAr
  by_contra hbad
  obtain ⟨word, hlen, hword, hcap⟩ := exists_chainSignatureWords A H.len hL
    (C := C) (Nat.sub_le_sub_right (maximalSignatures_card_le V hAr) 1)
  let R := A.attach.image (assignedRow H.len word)
  have hlocal : Local r R := H.shifted.local_of_prefix_witnesses H.local_property (by
    intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    have ha := hA a.property
    obtain ⟨_, _, D, hD, hdom⟩ := mem_dominanceClosure.mp ha
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hD
    have hEH := (mem_residualFamily.mp hE).1
    exact ⟨E, hEH, seed_prefixCount_le_assignedRow hL hlen hword a
      (expandedFamily_inside _ ha) hcap hE (H.inside E hEH) hdom⟩)
  have hR : R.card ≤ r := (Finset.card_image_le.trans_eq Finset.card_attach).trans hAr
  exact assignedRows_no_transversal_two hword hbad (hlocal R (fun _ h => h) hR)

/-- The amplified admissible family at rank Lk. -/
noncomputable def Admissible.amplify {r w k : ℕ} (H : Admissible r w k) {L : ℕ}
    (hL : 0 < L) (ht : (Nat.choose r (r / 2) - 1) * w < H.transversalNumber) :
    Admissible r w (L * k) where
  len := expandedLengths H.len (Nat.choose r (r / 2) - 1) L
  edges := expandedFamily H.edges H.len (Nat.choose r (r / 2) - 1) L k
  nonempty := H.expandedFamily_nonempty ht
  rank_pos := Nat.mul_pos hL H.rank_pos
  uniform := expandedFamily_uniform
  inside := expandedFamily_inside
  shifted := expandedFamily_shifted _ _ _ _ _
  local_property := expandedFamily_local H hL

/-- The signed estimate in Theorem 1 for the amplified admissible family. -/
theorem Admissible.amplify_transversalNumber_ge {r w k : ℕ} (H : Admissible r w k)
    {L : ℕ} (hL : 0 < L) (ht : (Nat.choose r (r / 2) - 1) * w < H.transversalNumber) :
    (L : ℤ) * ((H.transversalNumber : ℤ) - (Nat.choose r (r / 2) : ℤ) * w) + w ≤
      ((H.amplify hL ht).transversalNumber : ℤ) := by
  have h := expandedFamily_tau_ge_int (C := Nat.choose r (r / 2) - 1) H hL ht.le
  have hm : 1 ≤ Nat.choose r (r / 2) := Nat.choose_pos (Nat.div_le_self _ _)
  rw [Int.ofNat_sub hm] at h
  calc
    _ = (L : ℤ) * ((H.transversalNumber : ℤ) -
          ((Nat.choose r (r / 2) : ℤ) - 1) * w) - ((L : ℤ) - 1) * w := by ring
    _ ≤ _ := h

end OrderedChains

#print axioms OrderedChains.exists_chainSignatureWords
#print axioms OrderedChains.assignedRow
#print axioms OrderedChains.assignedRows_no_transversal_two
#print axioms OrderedChains.prefixCount_le_signatureSum
#print axioms OrderedChains.seed_prefixCount_le_assignedRow
#print axioms OrderedChains.expandedFamily_local
#print axioms OrderedChains.Admissible.amplify
#print axioms OrderedChains.Admissible.amplify_transversalNumber_ge
