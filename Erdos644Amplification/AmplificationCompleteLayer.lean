module

public import Erdos644Amplification.AmplificationCombinatorics
public import Mathlib.Tactic

@[expose] public section

namespace OrderedChains

/-- The complete layer on a single chain realizes the stated transversal number. -/
theorem exists_completeLayer {r w k : ℕ} (hr : 3 ≤ r) (hw : 0 < w) (hk : 0 < k) :
    ∃ H : Admissible r w k, H.transversalNumber = (k - 1) / (r - 1) + 1 := by
  classical
  let d := (k - 1) / (r - 1)
  let n := k + d
  let c : Fin w := ⟨0, hw⟩
  let len (i : Fin w) := if i = c then n else 0
  let V := ground len
  have hmem (i : Fin w) (x : ℕ) : (i, x) ∈ V ↔ i = c ∧ x < n := by
    by_cases hi : i = c <;> simp [V, len, hi]
  have hV : V.card = n := by
    have heq : V = (Finset.range n).image (fun x => (c, x)) := by
      ext ⟨i, x⟩
      simp [hmem, Prod.mk.injEq, eq_comm, and_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_range]
  have hkn : k ≤ V.card := by rw [hV]; exact Nat.le_add_right k d
  let H : Admissible r w k := {
    len := len
    edges := V.powersetCard k
    nonempty := Finset.powersetCard_nonempty.mpr hkn
    rank_pos := hk
    uniform := fun _ hE => (Finset.mem_powersetCard.mp hE).2
    inside := fun _ hE => (Finset.mem_powersetCard.mp hE).1
    shifted := by
      intro E hE i x y hx hy hyx
      obtain ⟨hEV, hEk⟩ := Finset.mem_powersetCard.mp hE
      obtain ⟨hi, hxn⟩ := (hmem i x).mp (hEV hx)
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨(hmem i y).mpr ⟨hi, hyx.trans hxn⟩,
          (Finset.erase_subset _ _).trans hEV⟩
      · rw [Finset.card_insert_of_notMem (fun hy' => hy (Finset.mem_of_mem_erase hy')),
          Finset.card_erase_of_mem hx, hEk]
        omega
    local_property := by
      intro A hA hAr
      let U := A.biUnion (fun E => V \ E)
      have hd : (r - 1) * d ≤ k - 1 := Nat.mul_comm _ _ ▸ Nat.div_mul_le_self (k - 1) (r - 1)
      have hrd : r * d < n := by
        have hsplit : (r - 1) + 1 = r := by omega
        calc
          r * d = (r - 1) * d + d := by
            conv_lhs => rw [← hsplit]
            rw [Nat.add_mul, one_mul]
          _ < n := by dsimp [n]; omega
      have hU : U.card < V.card := by
        rw [hV]
        calc
          U.card ≤ ∑ E ∈ A, (V \ E).card := Finset.card_biUnion_le
          _ = A.card * d := by
            rw [Finset.sum_congr rfl (g := fun _ => d) (fun E hE => by
              obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hA hE)
              rw [Finset.card_sdiff_of_subset hsub, hV, hcard]
              simp [n])]
            simp
          _ ≤ r * d := Nat.mul_le_mul_right d hAr
          _ < n := hrd
      obtain ⟨p, hpV, hpU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
      refine ⟨{p}, by simp, ?_⟩
      intro E hE
      have hpE : p ∈ E := by
        by_contra hpE
        exact hpU (Finset.mem_biUnion.mpr ⟨E, hE, Finset.mem_sdiff.mpr ⟨hpV, hpE⟩⟩)
      exact ⟨p, hpE, Finset.mem_singleton_self _⟩ }
  refine ⟨H, le_antisymm ?_ ?_⟩
  · have hdV : d + 1 ≤ V.card := by rw [hV]; dsimp [n]; omega
    obtain ⟨T, hTV, hTc⟩ := Finset.exists_subset_card_eq hdV
    have hT : Transversal H.edges T := by
      intro E hE
      obtain ⟨hEV, hEc⟩ := Finset.mem_powersetCard.mp hE
      by_contra hmiss
      have hsub : E ⊆ V \ T := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hEV hx, fun hxT => hmiss ⟨x, hx, hxT⟩⟩
      have hle := Finset.card_le_card hsub
      rw [hEc, Finset.card_sdiff_of_subset hTV, hV, hTc] at hle
      dsimp [n] at hle
      omega
    exact (tau_le hT).trans_eq hTc
  · obtain ⟨T, hTc, hT⟩ := exists_minimum H.noEmptyEdge
    change T.card = H.transversalNumber at hTc
    by_contra! hsmall
    have ht : T.card ≤ d := by
      rw [hTc]
      exact Nat.lt_succ_iff.mp hsmall
    have hle : k + T.card ≤ V.card := by
      rw [hV]
      exact Nat.add_le_add_left ht k
    have hsize : k ≤ (V \ T).card :=
      (Nat.le_sub_of_add_le hle).trans (Finset.le_card_sdiff T V)
    obtain ⟨E, hEs, hEc⟩ := Finset.exists_subset_card_eq hsize
    have hE : E ∈ H.edges := Finset.mem_powersetCard.mpr
      ⟨hEs.trans Finset.sdiff_subset, hEc⟩
    obtain ⟨x, hxE, hxT⟩ := hT E hE
    exact (Finset.mem_sdiff.mp (hEs hxE)).2 hxT

end OrderedChains

#print axioms OrderedChains.exists_completeLayer
