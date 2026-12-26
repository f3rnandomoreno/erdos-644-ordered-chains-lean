module

public import Erdos644Amplification.AmplificationDominance
public import Erdos644Amplification.Prefixes
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal cloning, closure by dominance, and the transversal estimate. -/

@[expose] public section

namespace OrderedChains

variable {w : ℕ}

/-- Replace each vertex at an original position x ≥ C by L consecutive copies. -/
def cloneEdge (C L : ℕ) (E : Edge w) : Edge w :=
  (E ×ˢ Finset.range L).image fun p =>
    (p.1.1, L * (p.1.2 - C) + p.2)

theorem mem_cloneEdge {C L : ℕ} {E : Edge w} {i : Fin w} {y : ℕ} :
    (i, y) ∈ cloneEdge C L E ↔
      ∃ x, (i, x) ∈ E ∧ L * (x - C) ≤ y ∧ y < L * (x - C + 1) := by
  constructor
  · intro h
    obtain ⟨⟨⟨a, x⟩, d⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hx, hd⟩ := Finset.mem_product.mp hp
    change (a, L * (x - C) + d) = (i, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨x, hx, Nat.le_add_right _ _, ?_⟩
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left (Finset.mem_range.mp hd) _
  · rintro ⟨x, hx, hlo, hhi⟩
    rw [Nat.mul_succ] at hhi
    refine Finset.mem_image.mpr ⟨((i, x), y - L * (x - C)), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr (by omega)⟩
    · change (i, L * (x - C) + (y - L * (x - C))) = (i, y)
      rw [Nat.add_sub_of_le hlo]

theorem cloneEdge_card {C L : ℕ} {E : Edge w} (hC : ∀ v ∈ E, C ≤ v.2) :
    (cloneEdge C L E).card = L * E.card := by
  unfold cloneEdge
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Nat.mul_comm]
  rintro ⟨⟨i, x⟩, a⟩ hp ⟨⟨j, z⟩, b⟩ hq he
  obtain ⟨hx, ha⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
  obtain ⟨hz, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
  change (i, L * (x - C) + a) = (j, L * (z - C) + b) at he
  obtain ⟨rfl, hpos⟩ := Prod.mk.inj he
  have div_copy (n d : ℕ) (hd : d ∈ Finset.range L) : (L * n + d) / L = n := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      exact Nat.le_add_right _ _
    · rw [Nat.mul_comm (n + 1), Nat.mul_succ]
      exact Nat.add_lt_add_left (Finset.mem_range.mp hd) _
  have hn := congrArg (· / L) hpos
  rw [div_copy _ _ ha, div_copy _ _ hb] at hn
  have hxC := hC (i, x) hx
  have hzC := hC (i, z) hz
  have : x = z := by omega
  subst z
  have : a = b := Nat.add_left_cancel hpos
  subst b
  rfl

/-- Chain lengths after deletion and cloning. -/
def expandedLengths (len : Fin w → ℕ) (C L : ℕ) : Fin w → ℕ :=
  fun i => L * (len i - C)

theorem cloneEdge_inside {C L : ℕ} {E : Edge w} {len : Fin w → ℕ}
    (hV : E ⊆ ground len) (hC : ∀ v ∈ E, C ≤ v.2) :
    cloneEdge C L E ⊆ ground (expandedLengths len C L) := by
  rintro ⟨i, y⟩ hy
  obtain ⟨x, hx, _, hhi⟩ := mem_cloneEdge.mp hy
  have hxlen := mem_ground.mp (hV hx)
  have hxC := hC (i, x) hx
  change x < len i at hxlen
  change C ≤ x at hxC
  apply mem_ground.mpr
  change y < L * (len i - C)
  exact hhi.trans_le (Nat.mul_le_mul_left L (by omega))

theorem prefixCount_cloneEdge {C L : ℕ} {E : Edge w}
    (hC : ∀ v ∈ E, C ≤ v.2) (i : Fin w) (j : ℕ) :
    prefixCount (cloneEdge C L E) i (L * j) = L * prefixCount E i (C + j) := by
  have he : prefixPart (cloneEdge C L E) i (L * j) =
      cloneEdge C L (prefixPart E i (C + j)) := by
    ext ⟨a, y⟩
    simp only [prefixPart, Finset.mem_filter, mem_cloneEdge]
    constructor
    · rintro ⟨⟨x, hx, hlo, hhi⟩, rfl, hy⟩
      have h := Nat.lt_of_mul_lt_mul_left (hlo.trans_lt hy)
      exact ⟨x, ⟨hx, rfl, by have := hC (a, x) hx; omega⟩, hlo, hhi⟩
    · rintro ⟨x, ⟨hx, rfl, hxj⟩, hlo, hhi⟩
      exact ⟨⟨x, hx, hlo, hhi⟩, rfl,
        hhi.trans_le (Nat.mul_le_mul_left L (by have := hC (a, x) hx; omega))⟩
  unfold prefixCount
  rw [he]
  exact cloneEdge_card (fun v hv => hC v (Finset.mem_filter.mp hv).1)

/-- The literal expanded edges, before taking the shifted closure. -/
def expandedSeeds (H : Family w) (C L : ℕ) : Family w :=
  (residualFamily H C).image (cloneEdge C L)

/-- The family from the cloning construction of Theorem 1. -/
noncomputable def expandedFamily (H : Family w) (len : Fin w → ℕ) (C L k : ℕ) :
    Family w :=
  dominanceClosure (expandedLengths len C L) (L * k) (expandedSeeds H C L)

theorem cloneEdge_mem_expandedFamily {H : Family w} {len : Fin w → ℕ} {C L k : ℕ}
    {E : Edge w} (hE : E ∈ residualFamily H C) (hV : E ⊆ ground len)
    (hk : E.card = k) : cloneEdge C L E ∈ expandedFamily H len C L k := by
  exact seed_mem_dominanceClosure (Finset.mem_image_of_mem _ hE)
    (cloneEdge_inside hV (mem_residualFamily.mp hE).2)
    ((cloneEdge_card (mem_residualFamily.mp hE).2).trans (congrArg (L * ·) hk))

theorem expandedFamily_inside {H : Family w} {len : Fin w → ℕ} {C L k : ℕ} :
    ∀ E ∈ expandedFamily H len C L k, E ⊆ ground (expandedLengths len C L) :=
  fun _ hE => (mem_dominanceClosure.mp hE).1

theorem expandedFamily_uniform {H : Family w} {len : Fin w → ℕ} {C L k : ℕ} :
    ∀ E ∈ expandedFamily H len C L k, E.card = L * k :=
  dominanceClosure_uniform

theorem expandedFamily_shifted (H : Family w) (len : Fin w → ℕ) (C L k : ℕ) :
    Shifted (expandedFamily H len C L k) :=
  dominanceClosure_shifted _ _ _

theorem expandedFamily_noEmptyEdge (H : Family w) (len : Fin w → ℕ) (C : ℕ)
    {L k : ℕ} (hL : 0 < L) (hk : 0 < k) : HasNoEmptyEdge (expandedFamily H len C L k) :=
  fun E hE => Finset.card_pos.mp ((expandedFamily_uniform E hE).symm ▸ Nat.mul_pos hL hk)

theorem expandedFamily_nonempty {H : Family w} {len : Fin w → ℕ} {C L k : ℕ}
    (hR : (residualFamily H C).Nonempty) (hV : ∀ E ∈ H, E ⊆ ground len)
    (hk : ∀ E ∈ H, E.card = k) : (expandedFamily H len C L k).Nonempty := by
  obtain ⟨E, hE⟩ := hR
  have hH := (mem_residualFamily.mp hE).1
  exact ⟨_, cloneEdge_mem_expandedFamily hE (hV E hH) (hk E hH)⟩

theorem ground_card (n : Fin w → ℕ) : (ground n).card = ∑ i, n i := by
  rw [← sum_chainPart_card]
  apply Finset.sum_congr rfl
  intro i _
  have he : chainPart (ground n) i =
      (Finset.range (n i)).image (fun x => (i, x)) := by
    ext ⟨j, x⟩
    simp only [chainPart, Finset.mem_filter, mem_ground, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨hy, rfl⟩
  rw [he, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro x y h
    exact congrArg Prod.snd h

theorem eq_ground_of_prefix {T : Edge w}
    (hT : ∀ i x y, (i, x) ∈ T → y < x → (i, y) ∈ T) :
    ∃ n : Fin w → ℕ, T = ground n := by
  let n (i : Fin w) := (chainPart T i).sup (fun v => v.2 + 1)
  refine ⟨n, ?_⟩
  ext ⟨i, x⟩
  rw [mem_ground]
  change (i, x) ∈ T ↔ x < n i
  constructor
  · intro hx
    apply Finset.lt_sup_iff.mpr
    exact ⟨(i, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, Nat.lt_succ_self x⟩
  · intro hx
    obtain ⟨⟨j, y⟩, hy, hyx⟩ := Finset.lt_sup_iff.mp hx
    obtain ⟨hyT, rfl⟩ := Finset.mem_filter.mp hy
    change x < y + 1 at hyx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hyx) with h | rfl
    · exact hT _ y x hyT h
    · exact hyT

/-- The selected prefix of each surviving chain, in the original coordinates. -/
def projectPrefix (C L : ℕ) (n : Fin w → ℕ) : Edge w :=
  (ground fun i => ChainPrefixes.up L (n i)).image fun v => (v.1, C + v.2)

theorem projectPrefix_card (C L : ℕ) (n : Fin w → ℕ) :
    (projectPrefix C L n).card = ∑ i, ChainPrefixes.up L (n i) := by
  unfold projectPrefix
  rw [Finset.card_image_of_injective, ground_card]
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change (i, C + x) = (j, C + y) at h
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj h
  rw [Nat.add_left_cancel hxy]

theorem projectPrefix_inside {C L : ℕ} (hL : 0 < L) {len n : Fin w → ℕ}
    (hT : ground n ⊆ ground (expandedLengths len C L)) :
    projectPrefix C L n ⊆ ground len := by
  intro v hv
  obtain ⟨⟨i, x⟩, hx, rfl⟩ := Finset.mem_image.mp hv
  have hn : n i ≤ L * (len i - C) := by
    by_contra! h
    have he : (i, L * (len i - C)) ∈ ground n := mem_ground.mpr h
    have hf := mem_ground.mp (hT he)
    exact (Nat.lt_irrefl _) hf
  have hu := (ChainPrefixes.up_le_iff hL).mpr hn
  have hxu : x < ChainPrefixes.up L (n i) := mem_ground.mp hx
  apply mem_ground.mpr
  change C + x < len i
  omega

theorem projectPrefix_transversal {H : Family w} {len : Fin w → ℕ} {C L k : ℕ}
    (hL : 0 < L) (hV : ∀ E ∈ H, E ⊆ ground len) (hk : ∀ E ∈ H, E.card = k)
    {n : Fin w → ℕ} (hT : Transversal (expandedFamily H len C L k) (ground n)) :
    Transversal (residualFamily H C) (projectPrefix C L n) := by
  intro E hE
  obtain ⟨hEH, hEC⟩ := mem_residualFamily.mp hE
  have hseed := cloneEdge_mem_expandedFamily (L := L) hE (hV E hEH) (hk E hEH)
  obtain ⟨⟨i, y⟩, hyE, hyT⟩ := hT _ hseed
  obtain ⟨x, hx, hlo, _⟩ := mem_cloneEdge.mp hyE
  have hy : y < n i := mem_ground.mp hyT
  have hxu : x - C < ChainPrefixes.up L (n i) := by
    by_contra! h
    have := (ChainPrefixes.up_le_iff hL).mp h
    omega
  have hxC : C ≤ x := hEC (i, x) hx
  refine ⟨(i, x), hx, Finset.mem_image.mpr ⟨(i, x - C), mem_ground.mpr hxu, ?_⟩⟩
  change (i, C + (x - C)) = (i, x)
  rw [Nat.add_sub_of_le hxC]

theorem projectPrefix_rounding_loss (C : ℕ) {L : ℕ} (hL : 0 < L) (n : Fin w → ℕ) :
    L * (projectPrefix C L n).card ≤ (ground n).card + (L - 1) * w := by
  rw [projectPrefix_card, ground_card, Finset.mul_sum]
  calc
    (∑ i, L * ChainPrefixes.up L (n i)) ≤ ∑ i, (n i + (L - 1)) :=
      Finset.sum_le_sum fun i _ => (ChainPrefixes.up_bounds hL (n i)).2
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Nat.mul_comm]

/-- Transversal estimate before subtracting the rounding loss. -/
theorem expandedFamily_tau_add_ge {H : Family w} {len : Fin w → ℕ} {C L k : ℕ}
    (hL : 0 < L) (hk : 0 < k) (hH : HasNoEmptyEdge H)
    (hV : ∀ E ∈ H, E ⊆ ground len) (hu : ∀ E ∈ H, E.card = k) :
    L * (tau H hH - C * w) ≤
      tau (expandedFamily H len C L k) (expandedFamily_noEmptyEdge H len C hL hk)
        + (L - 1) * w := by
  obtain ⟨T, _, hcard, hT, hprefix⟩ := exists_minimum_prefix_of_shifted
    (expandedFamily_noEmptyEdge H len C hL hk) expandedFamily_inside
    (expandedFamily_shifted H len C L k)
  obtain ⟨n, rfl⟩ := eq_ground_of_prefix hprefix
  have hproj := projectPrefix_transversal hL hV hu hT
  have hbase := (residualFamily_tau_ge C hH hV).trans
    (tau_le (h := residualFamily_noEmptyEdge hH) hproj)
  exact (Nat.mul_le_mul_left L hbase).trans (hcard ▸ projectPrefix_rounding_loss C hL n)

/-- The transversal inequality of Theorem 1 in natural numbers. -/
theorem expandedFamily_tau_ge {r w k : ℕ} (H : Admissible r w k) {C L : ℕ}
    (hL : 0 < L) :
    L * (H.transversalNumber - C * w) - (L - 1) * w ≤
      tau (expandedFamily H.edges H.len C L k)
        (expandedFamily_noEmptyEdge H.edges H.len C hL H.rank_pos) := by
  exact Nat.sub_le_iff_le_add.mpr
    (expandedFamily_tau_add_ge hL H.rank_pos H.noEmptyEdge H.inside H.uniform)

/-- The displayed estimate of Theorem 1 with signed subtraction. -/
theorem expandedFamily_tau_ge_int {r w k : ℕ} (H : Admissible r w k) {C L : ℕ}
    (hL : 0 < L) (ht : C * w ≤ H.transversalNumber) :
    (L : ℤ) * ((H.transversalNumber : ℤ) - (C : ℤ) * w) - ((L : ℤ) - 1) * w ≤
      (tau (expandedFamily H.edges H.len C L k)
        (expandedFamily_noEmptyEdge H.edges H.len C hL H.rank_pos) : ℤ) := by
  have h := expandedFamily_tau_add_ge (C := C) hL H.rank_pos H.noEmptyEdge H.inside H.uniform
  have h' : (↑(L * (H.transversalNumber - C * w)) : ℤ) ≤
      ↑(tau (expandedFamily H.edges H.len C L k)
        (expandedFamily_noEmptyEdge H.edges H.len C hL H.rank_pos) + (L - 1) * w) := by
    exact_mod_cast h
  push_cast [Int.ofNat_sub ht, Int.ofNat_sub (Nat.succ_le_of_lt hL)] at h'
  omega

theorem Admissible.expandedFamily_nonempty {r w k : ℕ} (H : Admissible r w k)
    {C L : ℕ} (ht : C * w < H.transversalNumber) :
    (expandedFamily H.edges H.len C L k).Nonempty :=
  OrderedChains.expandedFamily_nonempty
    (residualFamily_nonempty H.noEmptyEdge H.inside ht) H.inside H.uniform

end OrderedChains

#print axioms OrderedChains.cloneEdge
#print axioms OrderedChains.mem_cloneEdge
#print axioms OrderedChains.cloneEdge_card
#print axioms OrderedChains.expandedLengths
#print axioms OrderedChains.cloneEdge_inside
#print axioms OrderedChains.prefixCount_cloneEdge
#print axioms OrderedChains.expandedSeeds
#print axioms OrderedChains.expandedFamily
#print axioms OrderedChains.cloneEdge_mem_expandedFamily
#print axioms OrderedChains.expandedFamily_inside
#print axioms OrderedChains.expandedFamily_uniform
#print axioms OrderedChains.expandedFamily_shifted
#print axioms OrderedChains.expandedFamily_noEmptyEdge
#print axioms OrderedChains.expandedFamily_nonempty
#print axioms OrderedChains.ground_card
#print axioms OrderedChains.eq_ground_of_prefix
#print axioms OrderedChains.projectPrefix
#print axioms OrderedChains.projectPrefix_card
#print axioms OrderedChains.projectPrefix_inside
#print axioms OrderedChains.projectPrefix_transversal
#print axioms OrderedChains.projectPrefix_rounding_loss
#print axioms OrderedChains.expandedFamily_tau_add_ge
#print axioms OrderedChains.expandedFamily_tau_ge
#print axioms OrderedChains.expandedFamily_tau_ge_int
#print axioms OrderedChains.Admissible.expandedFamily_nonempty
