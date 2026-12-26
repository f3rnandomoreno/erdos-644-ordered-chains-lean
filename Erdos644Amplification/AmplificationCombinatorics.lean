module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Image

/-! Finite families on ordered chains and rank padding (Lemma 2). -/

@[expose] public section

namespace OrderedChains

abbrev Vertex (w : ℕ) := Fin w × ℕ
abbrev Edge (w : ℕ) := Finset (Vertex w)
abbrev Family (w : ℕ) := Finset (Edge w)

def ground {w : ℕ} (len : Fin w → ℕ) : Edge w :=
  Finset.univ.biUnion fun i => (Finset.range (len i)).image fun x => (i, x)

@[simp] theorem mem_ground {w : ℕ} {len : Fin w → ℕ} {v : Vertex w} :
    v ∈ ground len ↔ v.2 < len v.1 := by
  rcases v with ⟨i, x⟩
  simp [ground, Prod.mk.injEq]

section Transversals

variable {α : Type*} [DecidableEq α]

def Transversal (H : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ E ∈ H, ∃ x ∈ E, x ∈ T

def Local (r : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ A ⊆ H, A.card ≤ r → ∃ T : Finset α, T.card ≤ 2 ∧ Transversal A T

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

theorem tau_le {H : Finset (Finset α)} {h : HasNoEmptyEdge H}
    {T : Finset α} (hT : Transversal H T) : tau H h ≤ T.card := by
  classical
  exact Nat.find_min' (exists_transversal h) ⟨T, rfl, hT⟩

theorem exists_minimum {H : Finset (Finset α)} (h : HasNoEmptyEdge H) :
    ∃ T : Finset α, T.card = tau H h ∧ Transversal H T := by
  classical
  exact Nat.find_spec (exists_transversal h)

theorem exists_minimum_in {H : Finset (Finset α)} (h : HasNoEmptyEdge H)
    {V : Finset α} (hV : ∀ E ∈ H, E ⊆ V) :
    ∃ T ⊆ V, T.card = tau H h ∧ Transversal H T := by
  obtain ⟨T, hcard, hT⟩ := exists_minimum h
  have hit : Transversal H (T ∩ V) := by
    intro E hE
    obtain ⟨x, hxE, hxT⟩ := hT E hE
    exact ⟨x, hxE, Finset.mem_inter.mpr ⟨hxT, hV E hE hxE⟩⟩
  exact ⟨T ∩ V, Finset.inter_subset_right, le_antisymm
    (hcard ▸ Finset.card_le_card Finset.inter_subset_left) (tau_le hit), hit⟩

/-- Every new edge contains a seed from the old family. -/
def HasSeeds (H G : Finset (Finset α)) : Prop :=
  ∀ E ∈ G, ∃ D ∈ H, D ⊆ E

omit [DecidableEq α] in
theorem HasSeeds.transversal {H G : Finset (Finset α)} (h : HasSeeds H G)
    {T : Finset α} (hT : Transversal H T) : Transversal G T := by
  intro E hE
  obtain ⟨D, hD, hDE⟩ := h E hE
  obtain ⟨x, hxD, hxT⟩ := hT D hD
  exact ⟨x, hDE hxD, hxT⟩

theorem HasSeeds.tau_le {H G : Finset (Finset α)} (h : HasSeeds H G)
    {hH : HasNoEmptyEdge H} {hG : HasNoEmptyEdge G} :
    tau G hG ≤ tau H hH := by
  obtain ⟨T, hcard, hT⟩ := exists_minimum hH
  exact hcard ▸ OrderedChains.tau_le (h.transversal hT)

theorem tau_mono {H G : Finset (Finset α)} (h : H ⊆ G)
    {hH : HasNoEmptyEdge H} {hG : HasNoEmptyEdge G} :
    tau H hH ≤ tau G hG :=
  HasSeeds.tau_le (fun E hE => ⟨E, h hE, Finset.Subset.rfl⟩)

theorem HasSeeds.local {r : ℕ} {H G : Finset (Finset α)} (h : HasSeeds H G)
    (hH : Local r H) : Local r G := by
  classical
  intro A hA hr
  have hs : ∀ E : A, ∃ D ∈ H, D ⊆ (E : Finset α) :=
    fun E => h E (hA E.property)
  choose seed hseed hsub using hs
  let B := A.attach.image seed
  have hBH : B ⊆ H := by
    intro D hD
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hD
    exact hseed E
  have hBr : B.card ≤ r := (Finset.card_image_le.trans_eq Finset.card_attach).trans hr
  obtain ⟨T, hc, ht⟩ := hH B hBH hBr
  refine ⟨T, hc, HasSeeds.transversal ?_ ht⟩
  intro E hE
  exact ⟨seed ⟨E, hE⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hsub ⟨E, hE⟩⟩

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

noncomputable def Admissible.transversalNumber {r w k : ℕ} (H : Admissible r w k) : ℕ :=
  tau H.edges H.noEmptyEdge


section RankExtension

variable {α : Type*} [DecidableEq α]

/-- All rank-K subsets of V that contain an old edge. -/
noncomputable def rankExtension (V : Finset α) (K : ℕ)
    (H : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact (V.powersetCard K).filter (fun E => ∃ D ∈ H, D ⊆ E)

theorem mem_rankExtension {V : Finset α} {K : ℕ} {H : Finset (Finset α)}
    {E : Finset α} :
    E ∈ rankExtension V K H ↔ E ⊆ V ∧ E.card = K ∧ ∃ D ∈ H, D ⊆ E := by
  classical
  simp [rankExtension, Finset.mem_powersetCard, and_assoc]

theorem rankExtension_nonempty {V : Finset α} {K : ℕ} {H : Finset (Finset α)}
    (hH : H.Nonempty) (hV : ∀ D ∈ H, D ⊆ V) (hr : ∀ D ∈ H, D.card ≤ K)
    (hK : K ≤ V.card) : (rankExtension V K H).Nonempty := by
  obtain ⟨D, hD⟩ := hH
  obtain ⟨E, hDE, hEV, hE⟩ := Finset.exists_subsuperset_card_eq (hV D hD) (hr D hD) hK
  exact ⟨E, mem_rankExtension.mpr ⟨hEV, hE, D, hD, hDE⟩⟩

theorem rankExtension_tau {V : Finset α} {K : ℕ} {H : Finset (Finset α)}
    {hH : HasNoEmptyEdge H} {hG : HasNoEmptyEdge (rankExtension V K H)}
    (hV : ∀ D ∈ H, D ⊆ V) (hr : ∀ D ∈ H, D.card ≤ K)
    (hsize : K + tau H hH ≤ V.card + 1) :
    tau (rankExtension V K H) hG = tau H hH := by
  classical
  refine le_antisymm (HasSeeds.tau_le fun E hE => (mem_rankExtension.mp hE).2.2) ?_
  obtain ⟨T, ht, hT⟩ := exists_minimum hG
  rw [← ht]
  apply Nat.le_of_not_gt
  intro hsmall
  have hmiss : ¬ Transversal H T := fun hhit => Nat.not_le_of_lt hsmall (tau_le hhit)
  unfold Transversal at hmiss
  push Not at hmiss
  obtain ⟨D, hD, hdisj⟩ := hmiss
  have hDV : D ⊆ V \ T := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hV D hD hx, hdisj x hx⟩
  have hcapacity : K ≤ (V \ T).card := by
    have := Finset.le_card_sdiff T V
    omega
  obtain ⟨E, hDE, hEV, hE⟩ := Finset.exists_subsuperset_card_eq hDV (hr D hD) hcapacity
  have hEG : E ∈ rankExtension V K H :=
    mem_rankExtension.mpr ⟨hEV.trans Finset.sdiff_subset, hE, D, hD, hDE⟩
  obtain ⟨x, hxE, hxT⟩ := hT E hEG
  exact (Finset.mem_sdiff.mp (hEV hxE)).2 hxT

end RankExtension

theorem rankExtension_shifted {w K : ℕ} {len : Fin w → ℕ} {H : Family w}
    (hH : Shifted H) : Shifted (rankExtension (ground len) K H) := by
  intro E hE i x y hx hy hyx
  obtain ⟨hEV, hcard, D, hD, hDE⟩ := mem_rankExtension.mp hE
  have hyV : (i, y) ∈ ground len :=
    mem_ground.mpr (hyx.trans (mem_ground.mp (hEV hx)))
  refine mem_rankExtension.mpr ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hyV
    · exact hEV (Finset.mem_of_mem_erase hv)
  · rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx, hcard]
    have := Finset.card_pos.mpr ⟨_, hx⟩
    omega
  · by_cases hxD : (i, x) ∈ D
    · refine ⟨_, hH D hD i x y hxD (fun h => hy (hDE h)) hyx, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_insert_self _ _
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hDE hmem⟩)
    · refine ⟨D, hD, ?_⟩
      intro v hv
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨
        fun heq => hxD (heq ▸ hv), hDE hv⟩)

/-- Lemma 2. Append points to one chain, then take all K-sets containing an
old edge. The witness agrees with H on the lengths of the other chains. -/
theorem rank_padding {r w q K : ℕ} (H : Admissible r w q) (hK : q ≤ K) :
    ∃ G : Admissible r w K, G.transversalNumber = H.transversalNumber := by
  classical
  obtain ⟨D, hD⟩ := H.nonempty
  obtain ⟨v, _⟩ := H.noEmptyEdge D hD
  let c := v.1
  let N := K + H.transversalNumber
  let len : Fin w → ℕ := fun i => H.len i + if i = c then N else 0
  let V := ground len
  have hins : ∀ E ∈ H.edges, E ⊆ V := by
    intro E hE u hu
    exact mem_ground.mpr ((mem_ground.mp (H.inside E hE hu)).trans_le
      (Nat.le_add_right _ _))
  have hsize : N ≤ V.card := by
    let row := (Finset.range N).image fun x => (c, x)
    have hrow : row ⊆ V := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      apply mem_ground.mpr
      change x < H.len c + (if c = c then N else 0)
      rw [ite_eq_left rfl]
      exact (Finset.mem_range.mp hx).trans_le (Nat.le_add_left N (H.len c))
    have hcard : row.card = N := by
      exact (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).trans
        (Finset.card_range N)
    rw [← hcard]
    exact Finset.card_le_card hrow
  have hr : ∀ E ∈ H.edges, E.card ≤ K := fun E hE => H.uniform E hE ▸ hK
  have hne := rankExtension_nonempty H.nonempty hins hr ((Nat.le_add_right K _).trans hsize)
  have hseed : HasSeeds H.edges (rankExtension V K H.edges) :=
    fun E hE => (mem_rankExtension.mp hE).2.2
  let G : Admissible r w K :=
    { len := len
      edges := rankExtension V K H.edges
      nonempty := hne
      rank_pos := H.rank_pos.trans_le hK
      uniform := fun _ hE => (mem_rankExtension.mp hE).2.1
      inside := fun _ hE => (mem_rankExtension.mp hE).1
      shifted := rankExtension_shifted H.shifted
      local_property := hseed.local H.local_property }
  refine ⟨G, rankExtension_tau hins hr ?_⟩
  exact hsize.trans (Nat.le_add_right _ _)


/-- The bound from at most two disjoint edges, used to define the extremum. -/
theorem tau_le_two_rank {α : Type*} [DecidableEq α] {r k : ℕ}
    {H : Finset (Finset α)} {h : HasNoEmptyEdge H} (hne : H.Nonempty)
    (hu : ∀ E ∈ H, E.card = k) (hl : Local r H) (hr : 3 ≤ r) :
    tau H h ≤ 2 * k := by
  classical
  obtain ⟨A, hA⟩ := hne
  by_cases hAT : Transversal H A
  · have := tau_le (h := h) hAT
    rw [hu A hA] at this
    change tau H h ≤ 2 * k
    omega
  unfold Transversal at hAT
  push Not at hAT
  obtain ⟨B, hB, hBA⟩ := hAT
  have hhit : Transversal H (A ∪ B) := by
    by_contra hn
    unfold Transversal at hn
    push Not at hn
    obtain ⟨C, hC, hCAB⟩ := hn
    have hABC : ({A, B, C} : Finset (Finset α)) ⊆ H := by
      intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
    have hcard : ({A, B, C} : Finset (Finset α)).card ≤ r := by
      have h₂ := Finset.card_insert_le B ({C} : Finset (Finset α))
      have h₃ := Finset.card_insert_le A ({B, C} : Finset (Finset α))
      simp only [Finset.card_singleton] at h₂
      omega
    obtain ⟨T, ht, hT⟩ := hl _ hABC hcard
    obtain ⟨a, haA, haT⟩ := hT A (by simp)
    obtain ⟨b, hbB, hbT⟩ := hT B (by simp)
    obtain ⟨c, hcC, hcT⟩ := hT C (by simp)
    have hab : a ≠ b := fun e => hBA b hbB (e ▸ haA)
    have hac : a ≠ c := fun e => hCAB c hcC (Finset.mem_union_left _ (e ▸ haA))
    have hbc : b ≠ c := fun e => hCAB c hcC (Finset.mem_union_right _ (e ▸ hbB))
    have hsub : ({a, b, c} : Finset α) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haT
      · exact hbT
      · exact hcT
    have hbound := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton] at hbound
    omega
  calc
    tau H h ≤ (A ∪ B).card := tau_le hhit
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ = 2 * k := by
      rw [hu A hA, hu B hB]
      omega

theorem Admissible.transversalNumber_le {r w k : ℕ} (H : Admissible r w k)
    (hr : 3 ≤ r) : H.transversalNumber ≤ 2 * k :=
  tau_le_two_rank H.nonempty H.uniform H.local_property hr

theorem admissible_nonempty {r w k : ℕ} (hw : 0 < w) (hk : 0 < k) :
    Nonempty (Admissible r w k) := by
  let c : Fin w := ⟨0, hw⟩
  let E : Edge w := (Finset.range k).image (fun x => (c, x))
  have hm (i : Fin w) (x : ℕ) : (i, x) ∈ E ↔ i = c ∧ x < k := by
    simp [E, Prod.mk.injEq, and_comm, eq_comm]
  refine ⟨{ len := fun i => if i = c then k else 0
            edges := {E}
            nonempty := Finset.singleton_nonempty _
            rank_pos := hk
            uniform := ?_
            inside := ?_
            shifted := ?_
            local_property := ?_ }⟩
  · intro D hD
    rw [Finset.mem_singleton.mp hD]
    exact (Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).trans
      (Finset.card_range k)
  · intro D hD v hv
    rw [Finset.mem_singleton.mp hD] at hv
    obtain ⟨hc, hlt⟩ := (hm v.1 v.2).mp hv
    exact mem_ground.mpr (by simpa [hc] using hlt)
  · intro D hD i x y hx hy hyx
    rw [Finset.mem_singleton.mp hD] at hx hy
    obtain ⟨hi, hlt⟩ := (hm i x).mp hx
    exact (hy ((hm i y).mpr ⟨hi, hyx.trans hlt⟩)).elim
  · intro A hA _
    refine ⟨{(c, 0)}, by simp, ?_⟩
    intro D hD
    rw [Finset.mem_singleton.mp (hA hD)]
    exact ⟨(c, 0), (hm c 0).mpr ⟨rfl, hk⟩, Finset.mem_singleton_self _⟩

/-- The possible transversal numbers in the range [0,2k]. For r ≥ 3 the
uniform upper bound shows that the filter includes every realized value. -/
noncomputable def extremalValues (r w k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 * k + 1)).filter
    (fun t => ∃ H : Admissible r w k, H.transversalNumber = t)

/-- The F argument of the analytic stage, with r fixed. -/
noncomputable def Fw (r w k : ℕ) : ℕ := (extremalValues r w k).sup id

theorem realized_mem_extremalValues {r w k : ℕ} (hr : 3 ≤ r) (H : Admissible r w k) :
    H.transversalNumber ∈ extremalValues r w k := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (H.transversalNumber_le hr)), H, rfl⟩

theorem le_Fw {r w k : ℕ} (hr : 3 ≤ r) (H : Admissible r w k) :
    H.transversalNumber ≤ Fw r w k :=
  Finset.le_sup (f := id) (realized_mem_extremalValues hr H)

theorem Fw_realized {r w k : ℕ} (hr : 3 ≤ r) (hw : 0 < w) (hk : 0 < k) :
    ∃ H : Admissible r w k, H.transversalNumber = Fw r w k := by
  classical
  obtain ⟨H⟩ := admissible_nonempty (r := r) hw hk
  obtain ⟨t, ht, hsup⟩ := Finset.exists_mem_eq_sup _
    ⟨_, realized_mem_extremalValues hr H⟩ id
  obtain ⟨G, hG⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨G, hG.trans hsup.symm⟩

theorem Fw_le_two_rank {r w k : ℕ} (hr : 3 ≤ r) (hw : 0 < w) (hk : 0 < k) :
    Fw r w k ≤ 2 * k := by
  obtain ⟨H, hH⟩ := Fw_realized hr hw hk
  exact hH ▸ H.transversalNumber_le hr

theorem Fw_rank_mono {r w q K : ℕ} (hr : 3 ≤ r) (hw : 0 < w)
    (hq : 0 < q) (hK : q ≤ K) : Fw r w q ≤ Fw r w K := by
  obtain ⟨H, hH⟩ := Fw_realized hr hw hq
  obtain ⟨G, hG⟩ := rank_padding H hK
  rw [← hH, ← hG]
  exact le_Fw hr G


/-- A minimum transversal of a shifted family can be taken to be an initial
segment in every chain. Minimize the sum of positions among the minima. -/
theorem exists_minimum_prefix_of_shifted {w : ℕ} {H : Family w}
    {len : Fin w → ℕ} (hH : HasNoEmptyEdge H)
    (hV : ∀ E ∈ H, E ⊆ ground len) (hshifted : Shifted H) :
    ∃ T ⊆ ground len, T.card = tau H hH ∧ Transversal H T ∧
      ∀ i x y, (i, x) ∈ T → y < x → (i, y) ∈ T := by
  classical
  let weight (T : Edge w) := T.sum Prod.snd
  let Good (T : Edge w) :=
    T ⊆ ground len ∧ T.card = tau H hH ∧ Transversal H T
  have hw : ∃ n : ℕ, ∃ T : Edge w, Good T ∧ weight T = n := by
    obtain ⟨T, hTV, hTc, hTh⟩ := exists_minimum_in hH hV
    exact ⟨weight T, T, ⟨hTV, hTc, hTh⟩, rfl⟩
  obtain ⟨T, ⟨hTV, hTc, hTh⟩, hTw⟩ := Nat.find_spec hw
  refine ⟨T, hTV, hTc, hTh, ?_⟩
  intro i x y hx hyx
  by_contra hy
  let S := insert (i, y) (T.erase (i, x))
  have hyS : (i, y) ∈ S := Finset.mem_insert_self _ _
  have hyv : (i, y) ∈ ground len :=
    mem_ground.mpr (hyx.trans (mem_ground.mp (hTV hx)))
  have hsV : S ⊆ ground len := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hyv
    · exact hTV (Finset.mem_of_mem_erase hu)
  have hyErase : (i, y) ∉ T.erase (i, x) := fun h => hy (Finset.mem_of_mem_erase h)
  have hsCard : S.card = tau H hH := by
    change (insert (i, y) (T.erase (i, x))).card = _
    rw [Finset.card_insert_of_notMem hyErase, Finset.card_erase_of_mem hx, ← hTc]
    have := Finset.card_pos.mpr ⟨_, hx⟩
    omega
  have hsHit : Transversal H S := by
    intro E hE
    by_contra hn
    push Not at hn
    obtain ⟨u, huE, huT⟩ := hTh E hE
    have heq : u = (i, x) := by
      by_contra hne
      exact hn u huE (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, huT⟩))
    subst u
    have hshift := hshifted E hE i x y huE (fun h => hn _ h hyS) hyx
    obtain ⟨a, ha, haT⟩ := hTh _ hshift
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hy haT
    · obtain ⟨hne, haE⟩ := Finset.mem_erase.mp ha
      exact hn a haE (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, haT⟩))
  have hsWeight : weight S < weight T := by
    have he := Finset.sum_erase_add T Prod.snd hx
    change (T.erase (i, x)).sum Prod.snd + x = weight T at he
    change (insert (i, y) (T.erase (i, x))).sum Prod.snd < weight T
    rw [Finset.sum_insert hyErase]
    change y + (T.erase (i, x)).sum Prod.snd < weight T
    omega
  exact (Nat.not_le_of_lt (hTw ▸ hsWeight)) (Nat.find_min' hw
    ⟨S, ⟨hsV, hsCard, hsHit⟩, rfl⟩)

theorem exists_minimum_prefix {r w k : ℕ} (H : Admissible r w k) :
    ∃ T ⊆ ground H.len, T.card = H.transversalNumber ∧ Transversal H.edges T ∧
      ∀ i x y, (i, x) ∈ T → y < x → (i, y) ∈ T :=
  exists_minimum_prefix_of_shifted H.noEmptyEdge H.inside H.shifted

#print axioms mem_ground
#print axioms exists_transversal
#print axioms tau_le
#print axioms exists_minimum
#print axioms exists_minimum_in
#print axioms HasSeeds.transversal
#print axioms HasSeeds.tau_le
#print axioms tau_mono
#print axioms HasSeeds.local
#print axioms Admissible.noEmptyEdge

#print axioms mem_rankExtension
#print axioms rankExtension_nonempty
#print axioms rankExtension_tau
#print axioms rankExtension_shifted
#print axioms rank_padding

#print axioms tau_le_two_rank
#print axioms Admissible.transversalNumber_le
#print axioms admissible_nonempty
#print axioms realized_mem_extremalValues
#print axioms le_Fw
#print axioms Fw_realized
#print axioms Fw_le_two_rank
#print axioms Fw_rank_mono

#print axioms exists_minimum_prefix_of_shifted
#print axioms exists_minimum_prefix

end OrderedChains
