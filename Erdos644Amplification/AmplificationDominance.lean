module

public import Erdos644Amplification.AmplificationCombinatorics
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

/-!
# Combinatorial lemmas for Theorem 1

This module proves prefix dominance, the closure of seeds, the initial
deletion bound and row recovery. The clone and signature construction
of Theorem 1 still has to supply the prefix demands.
-/

@[expose] public section

namespace OrderedChains

variable {w : ℕ}

def chainPart (E : Edge w) (i : Fin w) : Edge w :=
  E.filter fun v => v.1 = i

def prefixPart (E : Edge w) (i : Fin w) (n : ℕ) : Edge w :=
  E.filter fun v => v.1 = i ∧ v.2 < n

/-- Count vertices in the first n positions, indexed from zero. -/
def prefixCount (E : Edge w) (i : Fin w) (n : ℕ) : ℕ :=
  (prefixPart E i n).card

/-- The first edge can be reached from the second by shifts to the left. -/
def PrefixDominates (D E : Edge w) : Prop :=
  (∀ i, (chainPart D i).card = (chainPart E i).card) ∧
  ∀ i n, prefixCount E i n ≤ prefixCount D i n

theorem PrefixDominates.refl (E : Edge w) : PrefixDominates E E :=
  ⟨fun _ => rfl, fun _ _ => le_rfl⟩

theorem PrefixDominates.trans {D E F : Edge w}
    (hDE : PrefixDominates D E) (hEF : PrefixDominates E F) :
    PrefixDominates D F :=
  ⟨fun i => (hDE.1 i).trans (hEF.1 i), fun i n => (hEF.2 i n).trans (hDE.2 i n)⟩

/-- An exchange subtracts the old contribution and adds the new contribution. -/
private theorem filtered_exchange (E : Edge w) (p : Vertex w → Prop)
    [DecidablePred p] {a b : Vertex w} (ha : a ∈ E) (hb : b ∉ E) :
    ((insert b (E.erase a)).filter p).card + (if p a then 1 else 0) =
      (E.filter p).card + (if p b then 1 else 0) := by
  have ha' : a ∉ E.erase a := Finset.notMem_erase _ _
  have hb' : b ∉ E.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hc (v : Vertex w) (hv : v ∉ E.erase a) :
      ((insert v (E.erase a)).filter p).card =
        ((E.erase a).filter p).card + (if p v then 1 else 0) := by
    by_cases h : p v
    · rw [Finset.filter_insert, ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem]
      exact fun he => hv (Finset.mem_filter.mp he).1
    · rw [Finset.filter_insert, ite_eq_right h, ite_eq_right h, Nat.add_zero]
  have hca := hc a ha'
  rw [Finset.insert_erase ha] at hca
  rw [hc b hb', hca]
  omega

theorem prefixDominates_exchange {E : Edge w} {i : Fin w} {x y : ℕ}
    (hx : (i, x) ∈ E) (hy : (i, y) ∉ E) (hyx : y < x) :
    PrefixDominates (insert (i, y) (E.erase (i, x))) E := by
  constructor
  · intro j
    have h := filtered_exchange E (fun v => v.1 = j) hx hy
    exact Nat.add_right_cancel h
  · intro j n
    have h := filtered_exchange E (fun v => v.1 = j ∧ v.2 < n) hx hy
    change prefixCount (insert (i, y) (E.erase (i, x))) j n +
      (if i = j ∧ x < n then 1 else 0) =
      prefixCount E j n + (if i = j ∧ y < n then 1 else 0) at h
    split at h <;> split at h <;> omega

/-- A directed single exchange, from the old edge to the shifted edge. -/
def LeftExchange (E F : Edge w) : Prop :=
  ∃ (i : Fin w) (x y : ℕ), (i, x) ∈ E ∧ (i, y) ∉ E ∧ y < x ∧
    F = insert (i, y) (E.erase (i, x))

private theorem exists_left_exchange {D E : Edge w}
    (h : PrefixDominates D E) (hne : D ≠ E) :
    ∃ F, LeftExchange E F ∧ PrefixDominates D F ∧ F.sum Prod.snd < E.sum Prod.snd := by
  have hnsub : ¬ E ⊆ D := by
    intro hsub
    apply hne
    refine Finset.Subset.antisymm ?_ hsub
    intro v hv
    have hs : chainPart E v.1 ⊆ chainPart D v.1 := by
      intro u hu
      simp only [chainPart, Finset.mem_filter] at hu ⊢
      exact ⟨hsub hu.1, hu.2⟩
    have he := Finset.eq_of_subset_of_card_le hs (h.1 v.1).le
    have hv' : v ∈ chainPart D v.1 := Finset.mem_filter.mpr ⟨hv, rfl⟩
    rw [← he] at hv'
    exact (Finset.mem_filter.mp hv').1
  obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp hnsub
  let i := v.1
  have hex : ∃ x, (i, x) ∈ E ∧ (i, x) ∉ D := ⟨v.2, hv, hvD⟩
  let x := Nat.find hex
  obtain ⟨hx, hxD⟩ := Nat.find_spec hex
  have earlier {z : ℕ} (hzx : z < x) (hz : (i, z) ∈ E) : (i, z) ∈ D := by
    by_contra hn
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hz, hn⟩)) hzx
  have hs : ¬ prefixPart D i (x + 1) ⊆ prefixPart E i (x + 1) := by
    intro hsub
    have he := Finset.eq_of_subset_of_card_le hsub (h.2 i (x + 1))
    have hx' : (i, x) ∈ prefixPart E i (x + 1) :=
      Finset.mem_filter.mpr ⟨hx, rfl, Nat.lt_succ_self x⟩
    rw [← he] at hx'
    exact hxD (Finset.mem_filter.mp hx').1
  obtain ⟨u, hu, huE⟩ := Finset.not_subset.mp hs
  obtain ⟨hyD, hui, huy⟩ := Finset.mem_filter.mp hu
  obtain ⟨j, y⟩ := u
  change j = i at hui
  subst j
  change y < x + 1 at huy
  have hy : (i, y) ∉ E := fun hm => huE (Finset.mem_filter.mpr ⟨hm, rfl, huy⟩)
  have hyx : y < x := by
    apply Nat.lt_of_le_of_ne (by omega)
    rintro rfl
    exact hxD hyD
  let F := insert (i, y) (E.erase (i, x))
  refine ⟨F, ⟨i, x, y, hx, hy, hyx, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact (h.1 j).trans ((prefixDominates_exchange hx hy hyx).1 j).symm
  · intro j n
    have he := filtered_exchange E (fun v => v.1 = j ∧ v.2 < n) hx hy
    change prefixCount F j n + (if i = j ∧ x < n then 1 else 0) =
      prefixCount E j n + (if i = j ∧ y < n then 1 else 0) at he
    have hd := h.2 j n
    by_cases hj : i = j
    · subst j
      simp only [true_and] at he
      by_cases hny : y < n
      · by_cases hnx : x < n
        · simp [hnx, hny] at he
          omega
        · have hlt : prefixCount E i n < prefixCount D i n := by
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rintro ⟨a, z⟩ hz
              obtain ⟨hzE, rfl, hzn⟩ := Finset.mem_filter.mp hz
              exact Finset.mem_filter.mpr ⟨earlier (by omega) hzE, rfl, hzn⟩
            · intro heq
              have hm : (i, y) ∈ prefixPart D i n :=
                Finset.mem_filter.mpr ⟨hyD, rfl, hny⟩
              rw [← heq] at hm
              exact hy (Finset.mem_filter.mp hm).1
          simp [hnx, hny] at he
          omega
      · have hnx : ¬ x < n := by omega
        simp [hnx, hny] at he
        omega
    · simp [hj] at he
      omega
  · have hs := Finset.sum_erase_add E Prod.snd hx
    dsimp [F]
    rw [Finset.sum_insert (fun hm => hy (Finset.mem_of_mem_erase hm))]
    change y + (E.erase (i, x)).sum Prod.snd < E.sum Prod.snd
    change (E.erase (i, x)).sum Prod.snd + x = E.sum Prod.snd at hs
    omega

/-- Prefix dominance exactly characterizes finite sequences of left exchanges. -/
theorem prefixDominates_iff_leftExchanges {D E : Edge w} :
    PrefixDominates D E ↔ Relation.ReflTransGen LeftExchange E D := by
  constructor
  · generalize hm : E.sum Prod.snd = m
    induction m using Nat.strong_induction_on generalizing E with
    | ind m ih =>
      intro h
      by_cases he : D = E
      · subst D
        exact .refl
      · obtain ⟨F, hx, hF, hlt⟩ := exists_left_exchange h he
        exact (Relation.ReflTransGen.single hx).trans (ih _ (hm ▸ hlt) rfl hF)
  · intro h
    induction h with
    | refl => exact PrefixDominates.refl E
    | tail _ hs ih =>
      obtain ⟨i, x, y, hx, hy, hyx, rfl⟩ := hs
      exact (prefixDominates_exchange hx hy hyx).trans ih

/-- Recover an edge in the original family from its chain counts and prefixes. -/
theorem Shifted.mem_of_prefixDominates {H : Family w} (hH : Shifted H)
    {D E : Edge w} (hE : E ∈ H) (h : PrefixDominates D E) : D ∈ H := by
  have hp := prefixDominates_iff_leftExchanges.mp h
  clear h
  induction hp with
  | refl => exact hE
  | tail _ hs ih =>
    obtain ⟨i, x, y, hx, hy, hyx, rfl⟩ := hs
    exact hH _ ih i x y hx hy hyx

theorem shifted_iff_prefix_closed {H : Family w} :
    Shifted H ↔ ∀ E ∈ H, ∀ D, PrefixDominates D E → D ∈ H := by
  constructor
  · intro h E hE D hDE
    exact h.mem_of_prefixDominates hE hDE
  · intro h E hE i x y hx hy hyx
    exact h E hE _ (prefixDominates_exchange hx hy hyx)

theorem sum_chainPart_card (E : Edge w) :
    (∑ i : Fin w, (chainPart E i).card) = E.card := by
  simpa only [chainPart, Finset.card_eq_sum_ones] using
    Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset (Fin w)))
      (g := Prod.fst) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))

theorem PrefixDominates.card_eq {D E : Edge w} (h : PrefixDominates D E) :
    D.card = E.card := by
  rw [← sum_chainPart_card D, ← sum_chainPart_card E]
  exact Finset.sum_congr rfl fun i _ => h.1 i

theorem PrefixDominates.subset_ground {D E : Edge w} {len : Fin w → ℕ}
    (h : PrefixDominates D E) (hV : E ⊆ ground len) : D ⊆ ground len := by
  have hp := prefixDominates_iff_leftExchanges.mp h
  clear h
  induction hp with
  | refl => exact hV
  | tail _ hs ih =>
    obtain ⟨i, x, y, hx, _, hyx, rfl⟩ := hs
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact mem_ground.mpr (hyx.trans (mem_ground.mp (ih hx)))
    · exact ih (Finset.mem_of_mem_erase hv)

/-- All rank-k edges on the given ground that dominate a seed. -/
noncomputable def dominanceClosure (len : Fin w → ℕ) (k : ℕ) (S : Family w) :
    Family w := by
  classical
  exact ((ground len).powersetCard k).filter (fun E => ∃ D ∈ S, PrefixDominates E D)

theorem mem_dominanceClosure {len : Fin w → ℕ} {k : ℕ} {S : Family w} {E : Edge w} :
    E ∈ dominanceClosure len k S ↔
      E ⊆ ground len ∧ E.card = k ∧ ∃ D ∈ S, PrefixDominates E D := by
  classical
  simp [dominanceClosure, Finset.mem_powersetCard, and_assoc]

theorem seed_mem_dominanceClosure {len : Fin w → ℕ} {k : ℕ} {S : Family w}
    {E : Edge w} (hS : E ∈ S) (hV : E ⊆ ground len) (hk : E.card = k) :
    E ∈ dominanceClosure len k S :=
  mem_dominanceClosure.mpr ⟨hV, hk, E, hS, PrefixDominates.refl E⟩

theorem dominanceClosure_uniform {len : Fin w → ℕ} {k : ℕ} {S : Family w} :
    ∀ E ∈ dominanceClosure len k S, E.card = k :=
  fun _ hE => (mem_dominanceClosure.mp hE).2.1

theorem dominanceClosure_shifted (len : Fin w → ℕ) (k : ℕ) (S : Family w) :
    Shifted (dominanceClosure len k S) := by
  intro E hE i x y hx hy hyx
  obtain ⟨hV, hk, D, hD, hED⟩ := mem_dominanceClosure.mp hE
  have hFE := prefixDominates_exchange hx hy hyx
  refine mem_dominanceClosure.mpr ⟨?_, hFE.card_eq.trans hk, D, hD, hFE.trans hED⟩
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact mem_ground.mpr (hyx.trans (mem_ground.mp (hV hx)))
  · exact hV (Finset.mem_of_mem_erase hv)

/-- For uniform seeds on the ground, the finite construction consists
exactly of the edges obtained from any seed by left exchanges. -/
theorem mem_dominanceClosure_iff_leftExchanges
    {len : Fin w → ℕ} {k : ℕ} {S : Family w} {E : Edge w}
    (hV : ∀ D ∈ S, D ⊆ ground len) (hk : ∀ D ∈ S, D.card = k) :
    E ∈ dominanceClosure len k S ↔ ∃ D ∈ S, Relation.ReflTransGen LeftExchange D E := by
  constructor
  · intro h
    obtain ⟨_, _, D, hD, hED⟩ := mem_dominanceClosure.mp h
    exact ⟨D, hD, prefixDominates_iff_leftExchanges.mp hED⟩
  · rintro ⟨D, hD, hp⟩
    have hED := prefixDominates_iff_leftExchanges.mpr hp
    exact mem_dominanceClosure.mpr ⟨hED.subset_ground (hV D hD),
      hED.card_eq.trans (hk D hD), D, hD, hED⟩

section InitialDeletion

/-- The first min(C, length) positions of every chain. -/
def initialPositions (len : Fin w → ℕ) (C : ℕ) : Edge w :=
  ground fun i => min C (len i)

theorem initialPositions_card_le (len : Fin w → ℕ) (C : ℕ) :
    (initialPositions len C).card ≤ C * w := by
  rw [← sum_chainPart_card]
  calc
    (∑ i : Fin w, (chainPart (initialPositions len C) i).card) ≤
        ∑ _i : Fin w, C := by
      apply Finset.sum_le_sum
      intro i _
      have he : chainPart (initialPositions len C) i =
          (Finset.range (min C (len i))).image (fun x => (i, x)) := by
        ext ⟨j, x⟩
        simp only [chainPart, Finset.mem_filter, initialPositions, mem_ground,
          Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨hx, rfl⟩
          exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨y, hy, rfl, rfl⟩
          exact ⟨hy, rfl⟩
      rw [he]
      exact Finset.card_image_le.trans (by simp)
    _ = C * w := by simp [Fintype.card_fin, Nat.mul_comm]

/-- Retain exactly the edges that avoid the deleted vertices. Coordinates
are kept on the original chains. -/
def residualFamily (H : Family w) (C : ℕ) : Family w :=
  H.filter fun E => ∀ v ∈ E, C ≤ v.2

@[simp] theorem mem_residualFamily {H : Family w} {C : ℕ} {E : Edge w} :
    E ∈ residualFamily H C ↔ E ∈ H ∧ ∀ v ∈ E, C ≤ v.2 :=
  Finset.mem_filter

theorem residualFamily_noEmptyEdge {H : Family w} {C : ℕ} (hH : HasNoEmptyEdge H) :
    HasNoEmptyEdge (residualFamily H C) :=
  fun E hE => hH E (mem_residualFamily.mp hE).1

theorem residualFamily_local {H : Family w} {C r : ℕ} (hH : Local r H) :
    Local r (residualFamily H C) :=
  fun A hA hr => hH A (fun _ hE => (mem_residualFamily.mp (hA hE)).1) hr

theorem mem_residualFamily_iff_disjoint {H : Family w} {len : Fin w → ℕ}
    {C : ℕ} {E : Edge w} (hV : E ⊆ ground len) :
    E ∈ residualFamily H C ↔ E ∈ H ∧ Disjoint E (initialPositions len C) := by
  rw [mem_residualFamily, Finset.disjoint_left]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · intro h v hv hd
    exact (Nat.not_lt_of_ge (h v hv)) ((mem_ground.mp hd).trans_le (min_le_left _ _))
  · intro h v hv
    apply Nat.le_of_not_gt
    intro hlt
    exact h hv (mem_ground.mpr (lt_min hlt (mem_ground.mp (hV hv))))

/-- Deletion loses at most C times the number of chains in transversal number. -/
theorem residualFamily_tau_ge {H : Family w} {len : Fin w → ℕ} (C : ℕ)
    (hH : HasNoEmptyEdge H) (hV : ∀ E ∈ H, E ⊆ ground len) :
    tau H hH - C * w ≤ tau (residualFamily H C) (residualFamily_noEmptyEdge hH) := by
  obtain ⟨T, ht, hT⟩ := exists_minimum (residualFamily_noEmptyEdge (C := C) hH)
  have hhit : Transversal H (T ∪ initialPositions len C) := by
    intro E hE
    by_cases hr : E ∈ residualFamily H C
    · obtain ⟨v, hv, hvT⟩ := hT E hr
      exact ⟨v, hv, Finset.mem_union_left _ hvT⟩
    · have hnot : ¬ ∀ v ∈ E, C ≤ v.2 := fun h => hr (mem_residualFamily.mpr ⟨hE, h⟩)
      push Not at hnot
      obtain ⟨v, hv, hlt⟩ := hnot
      have hd : v ∈ initialPositions len C :=
        mem_ground.mpr (lt_min hlt (mem_ground.mp (hV E hE hv)))
      exact ⟨v, hv, Finset.mem_union_right _ hd⟩
  have hb := (tau_le (h := hH) hhit).trans (Finset.card_union_le _ _)
  have hc := initialPositions_card_le len C
  omega

theorem residualFamily_nonempty {H : Family w} {len : Fin w → ℕ} {C : ℕ}
    (hH : HasNoEmptyEdge H) (hV : ∀ E ∈ H, E ⊆ ground len)
    (ht : C * w < tau H hH) : (residualFamily H C).Nonempty := by
  by_contra hn
  have he : Transversal (residualFamily H C) ∅ := fun E hE => (hn ⟨E, hE⟩).elim
  have hb := tau_le (h := residualFamily_noEmptyEdge hH) he
  have hc := residualFamily_tau_ge C hH hV
  simp only [Finset.card_empty] at hb
  omega

theorem residualFamily_prefixCount_zero {H : Family w} {C n : ℕ} {E : Edge w}
    (hE : E ∈ residualFamily H C) (i : Fin w) (hn : n ≤ C) :
    prefixCount E i n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hm, _, hlt⟩ := Finset.mem_filter.mp hv
  exact (Nat.not_lt_of_ge ((mem_residualFamily.mp hE).2 v hm))
    (hlt.trans_le hn)

end InitialDeletion

section RowRecovery

/-- Keep the earliest q(i) occurrences in each chain of an assigned row. -/
def truncateRow (A : Edge w) (q : Fin w → ℕ) : Edge w :=
  A.filter fun v => prefixCount A v.1 v.2 < q v.1

theorem truncateRow_subset (A : Edge w) (q : Fin w → ℕ) : truncateRow A q ⊆ A :=
  Finset.filter_subset _ _

theorem prefixCount_succ (A : Edge w) (i : Fin w) (n : ℕ) :
    prefixCount A i (n + 1) = prefixCount A i n + if (i, n) ∈ A then 1 else 0 := by
  have hn : (i, n) ∉ prefixPart A i n := by simp [prefixPart]
  by_cases h : (i, n) ∈ A
  · have he : prefixPart A i (n + 1) = insert (i, n) (prefixPart A i n) := by
      ext ⟨j, x⟩
      simp only [prefixPart, Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, rfl, hxn⟩
        by_cases he : x = n
        · exact Or.inl ⟨rfl, he⟩
        · exact Or.inr ⟨hx, rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hx, rfl, hxn⟩)
        · exact ⟨h, rfl, by omega⟩
        · exact ⟨hx, rfl, by omega⟩
    simp [prefixCount, he, h, Finset.card_insert_of_notMem hn]
  · have he : prefixPart A i (n + 1) = prefixPart A i n := by
      ext ⟨j, x⟩
      simp only [prefixPart, Finset.mem_filter]
      constructor
      · rintro ⟨hx, rfl, hxn⟩
        have hne : x ≠ n := fun he => h (he ▸ hx)
        exact ⟨hx, rfl, by omega⟩
      · rintro ⟨hx, rfl, hxn⟩
        exact ⟨hx, rfl, by omega⟩
    simp [prefixCount, he, h]

theorem prefixCount_truncateRow (A : Edge w) (q : Fin w → ℕ) (i : Fin w) (n : ℕ) :
    prefixCount (truncateRow A q) i n = min (prefixCount A i n) (q i) := by
  induction n with
  | zero => simp [prefixCount, prefixPart]
  | succ n ih =>
    rw [prefixCount_succ, prefixCount_succ A, ih]
    simp only [truncateRow, Finset.mem_filter]
    by_cases h : (i, n) ∈ A
    · by_cases hc : prefixCount A i n < q i
      · simp only [h, hc, and_self, ite_true]
        rw [min_eq_left (by omega), min_eq_left (by omega)]
      · simp only [h, hc, and_false, ite_false, ite_true, Nat.add_zero]
        rw [min_eq_right (by omega), min_eq_right (by omega)]
    · simp [h]

theorem prefixCount_eq_chainPart_card {A : Edge w} {i : Fin w} {n : ℕ}
    (hn : ∀ v ∈ A, v.2 < n) :
    prefixCount A i n = (chainPart A i).card := by
  unfold prefixCount
  congr 1
  ext v
  simp only [prefixPart, chainPart, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hn v h.1⟩⟩

/-- Sufficient prefix counts in an assigned row recover an original edge
contained in that row. The original seed fixes the truncation quotas. -/
theorem Shifted.recover_edge_of_prefix_le {H : Family w} (hH : Shifted H)
    {E A : Edge w} (hE : E ∈ H)
    (hprefix : ∀ i n, prefixCount E i n ≤ prefixCount A i n) :
    ∃ D ∈ H, D ⊆ A ∧ PrefixDominates D E := by
  let D := truncateRow A (fun i => (chainPart E i).card)
  have hDA : D ⊆ A := truncateRow_subset _ _
  have hp (i : Fin w) (n : ℕ) : prefixCount D i n =
      min (prefixCount A i n) (chainPart E i).card := prefixCount_truncateRow _ _ _ _
  have hdom : PrefixDominates D E := by
    constructor
    · intro i
      let n := (A ∪ E).sup Prod.snd + 1
      have hn (v : Vertex w) (hv : v ∈ A ∪ E) : v.2 < n :=
        Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv)
      have hnA := prefixCount_eq_chainPart_card (i := i)
        (fun v hv => hn v (Finset.mem_union_left E hv))
      have hnE := prefixCount_eq_chainPart_card (i := i)
        (fun v hv => hn v (Finset.mem_union_right A hv))
      have hnD := prefixCount_eq_chainPart_card (i := i)
        (fun v hv => hn v (Finset.mem_union_left E (hDA hv)))
      have hc := hprefix i n
      rw [hnE, hnA] at hc
      simpa only [hnD, hnA, min_eq_right hc] using hp i n
    · intro i n
      rw [hp]
      exact le_min (hprefix i n) (Finset.card_le_card (by
        intro v hv
        obtain ⟨hm, hj, _⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hm, hj⟩))
  exact ⟨D, hH.mem_of_prefixDominates hE hdom, hDA, hdom⟩

/-- Assigned rows satisfying prefix demands for original seeds inherit P_r. -/
theorem Shifted.local_of_prefix_witnesses {r : ℕ} {H R : Family w} (hH : Shifted H)
    (hlocal : Local r H)
    (hrows : ∀ A ∈ R, ∃ E ∈ H, ∀ i n, prefixCount E i n ≤ prefixCount A i n) :
    Local r R := by
  apply HasSeeds.local _ hlocal
  intro A hA
  obtain ⟨E, hE, hprefix⟩ := hrows A hA
  obtain ⟨D, hD, hDA, _⟩ := hH.recover_edge_of_prefix_le hE hprefix
  exact ⟨D, hD, hDA⟩

end RowRecovery

#print axioms chainPart
#print axioms prefixPart
#print axioms prefixCount
#print axioms PrefixDominates
#print axioms PrefixDominates.refl
#print axioms PrefixDominates.trans
#print axioms prefixDominates_exchange
#print axioms LeftExchange
#print axioms prefixDominates_iff_leftExchanges
#print axioms Shifted.mem_of_prefixDominates
#print axioms shifted_iff_prefix_closed
#print axioms sum_chainPart_card
#print axioms PrefixDominates.card_eq
#print axioms PrefixDominates.subset_ground
#print axioms dominanceClosure
#print axioms mem_dominanceClosure
#print axioms seed_mem_dominanceClosure
#print axioms dominanceClosure_uniform
#print axioms dominanceClosure_shifted
#print axioms mem_dominanceClosure_iff_leftExchanges
#print axioms initialPositions
#print axioms initialPositions_card_le
#print axioms residualFamily
#print axioms mem_residualFamily
#print axioms residualFamily_noEmptyEdge
#print axioms residualFamily_local
#print axioms mem_residualFamily_iff_disjoint
#print axioms residualFamily_tau_ge
#print axioms residualFamily_nonempty
#print axioms residualFamily_prefixCount_zero
#print axioms truncateRow
#print axioms truncateRow_subset
#print axioms prefixCount_succ
#print axioms prefixCount_truncateRow
#print axioms prefixCount_eq_chainPart_card
#print axioms Shifted.recover_edge_of_prefix_le
#print axioms Shifted.local_of_prefix_witnesses

end OrderedChains
