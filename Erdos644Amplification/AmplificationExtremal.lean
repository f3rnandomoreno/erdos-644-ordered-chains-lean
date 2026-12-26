module

public import Erdos644Amplification.AmplificationLocal
public import Erdos644Amplification.AmplificationAnalysis
public import Erdos644Amplification.AmplificationBudget
public import Erdos644Amplification.AmplificationCompleteLayer
public import Erdos644Amplification.AmplificationUnrestricted

open Filter
open scoped Topology

@[expose] public section

namespace OrderedChains

theorem Fw_finiteBound {r : ℕ} (hr : 3 ≤ r) : FiniteBound r (Fw r) := by
  intro w k K hw hk hkK
  obtain ⟨H, hH⟩ := Fw_realized hr hw hk
  let L := K / k
  have hL : 0 < L := Nat.div_pos hkK hk
  have hLK : L * k ≤ K := Nat.div_mul_le_self K k
  change (L : ℝ) * ((Fw r w k : ℝ) - (r.choose (r / 2) : ℝ) * w) + w ≤ Fw r w K
  rw [← hH]
  by_cases ht : (r.choose (r / 2) - 1) * w < H.transversalNumber
  · have hs := H.amplify_transversalNumber_ge hL ht
    calc
      _ ≤ ((H.amplify hL ht).transversalNumber : ℝ) := by exact_mod_cast hs
      _ ≤ Fw r w (L * k) := by exact_mod_cast le_Fw hr (H.amplify hL ht)
      _ ≤ Fw r w K := by exact_mod_cast Fw_rank_mono hr hw (Nat.mul_pos hL hk) hLK
  · have hm : 1 ≤ r.choose (r / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    have htR : (H.transversalNumber : ℝ) ≤
        ((r.choose (r / 2) : ℝ) - 1) * w := by
      rw [← Nat.cast_one, ← Nat.cast_sub hm, ← Nat.cast_mul]
      exact_mod_cast (le_of_not_gt ht)
    have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hwR : (0 : ℝ) ≤ w := by positivity
    have hdiff : (H.transversalNumber : ℝ) - (r.choose (r / 2) : ℝ) * w ≤
        -(w : ℝ) := by linarith
    calc
      _ ≤ (L : ℝ) * (-(w : ℝ)) + w :=
        add_le_add_left (mul_le_mul_of_nonneg_left hdiff (zero_le_one.trans hLR)) _
      _ ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hLR) hwR]
      _ ≤ _ := by positivity

theorem Fw_rankUpper {r : ℕ} (hr : 3 ≤ r) :
    ∀ w, 0 < w → RankUpper (Fw r w) :=
  fun _ hw _ hk => Fw_le_two_rank hr hw hk

theorem Fw_budgetMonotone {r : ℕ} (hr : 3 ≤ r) : BudgetMonotone (Fw r) := by
  intro k w v hk hw h
  obtain ⟨H, hH⟩ := Fw_realized hr hw hk
  rw [← hH]
  exact (H.transversalNumber_le_embedBudget h).trans (le_Fw hr (H.embedBudget h))

theorem Fw_completeLayerLower {r : ℕ} (hr : 3 ≤ r) : CompleteLayerLower r (Fw r) := by
  intro w k hw hk
  obtain ⟨H, hH⟩ := exists_completeLayer hr hw hk
  exact hH ▸ le_Fw hr H

theorem Fw_tendsto_fixed {r w : ℕ} (hr : 3 ≤ r) (hw : 0 < w) :
    Tendsto (ratio (Fw r w)) atTop (𝓝 (fixedLimit (Fw r) w)) :=
  tendsto_fixed (Fw_finiteBound hr) (Fw_rankUpper hr w hw) hw

theorem Fw_fixedLimit_pos {r w : ℕ} (hr : 3 ≤ r) (hw : 0 < w) :
    0 < fixedLimit (Fw r) w :=
  fixedLimit_pos hr (Fw_finiteBound hr) (Fw_rankUpper hr w hw) (Fw_completeLayerLower hr) hw

theorem Fw_tendsto_growing {r : ℕ} (hr : 3 ≤ r) (W : ℕ → ℕ)
    (hpos : ∀ k, 0 < k → 0 < W k) (hdiv : Tendsto W atTop atTop)
    (hsub : Tendsto (ratio W) atTop (𝓝 0)) :
    Tendsto (fun k => ratio (Fw r (W k)) k) atTop (𝓝 (commonLimit (Fw r))) :=
  tendsto_growing (Fw_finiteBound hr) (Fw_rankUpper hr) (Fw_budgetMonotone hr) W hpos hdiv hsub

/-- Corollary 4 for the unrestricted maximum. The admissible families
are supplied at each positive rank of the witnessing sequence. -/
theorem Fw_tendsto_unrestricted {r : ℕ} (hr : 3 ≤ r) (K W : ℕ → ℕ)
    (H : ∀ j, 0 < K j → Admissible r (W j) (K j))
    (hK : Tendsto K atTop atTop)
    (hsub : Tendsto (fun j => (W j : ℝ) / (K j : ℝ)) atTop (𝓝 0))
    (hnear : Tendsto
      (fun j => if hk : 0 < K j then ((H j hk).transversalNumber : ℝ) / (K j : ℝ) else 0)
      atTop (𝓝 (limsup (ratio (unrestrictedF r)) atTop))) :
    Tendsto (ratio (unrestrictedF r)) atTop (𝓝 (commonLimit (Fw r))) := by
  let T (j : ℕ) := if hk : 0 < K j then (H j hk).transversalNumber else 0
  have hW (j : ℕ) (hk : 0 < K j) : 0 < W j := by
    obtain ⟨E, hE⟩ := (H j hk).nonempty
    obtain ⟨x, _⟩ := (H j hk).noEmptyEdge E hE
    exact (Nat.zero_le x.1.val).trans_lt x.1.isLt
  have hT (j : ℕ) (hk : 0 < K j) : T j ≤ Fw r (W j) (K j) := by
    simpa [T, hk] using le_Fw hr (H j hk)
  have ht : Tendsto (fun j => (T j : ℝ) / (K j : ℝ)) atTop
      (𝓝 (limsup (ratio (unrestrictedF r)) atTop)) := by
    apply hnear.congr'
    filter_upwards [hK.eventually (eventually_ge_atTop (1 : ℕ))] with j hj
    have hk : 0 < K j := hj
    simp [T, hk]
  exact tendsto_unrestricted (Fw_finiteBound hr) (Fw_rankUpper hr)
    (fun _ _ => unrestrictedF_le_two_rank) (fun _ _ => Fw_le_unrestrictedF hr)
    K W T hW hK hsub hT ht

end OrderedChains

#print axioms OrderedChains.Fw_finiteBound
#print axioms OrderedChains.Fw_rankUpper
#print axioms OrderedChains.Fw_budgetMonotone
#print axioms OrderedChains.Fw_tendsto_fixed
#print axioms OrderedChains.Fw_tendsto_growing
#print axioms OrderedChains.Fw_completeLayerLower
#print axioms OrderedChains.Fw_fixedLimit_pos
#print axioms OrderedChains.Fw_tendsto_unrestricted
