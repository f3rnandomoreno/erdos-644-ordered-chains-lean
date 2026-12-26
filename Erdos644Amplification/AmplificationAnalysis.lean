module

public import Erdos644Amplification.AmplificationBasic
public import Mathlib.Tactic

open Filter Set
open scoped Topology

@[expose] public section

namespace OrderedChains

private theorem inv_rank :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem floor_ratio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun K : ℕ => ((K / k : ℕ) : ℝ) / K) atTop (𝓝 (1 / (k : ℝ))) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hl : Tendsto (fun K : ℕ => 1 / (k : ℝ) - (K : ℝ)⁻¹) atTop
      (𝓝 (1 / (k : ℝ))) := by
    simpa using tendsto_const_nhds.sub inv_rank
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have hKR : 0 < (K : ℝ) := by exact_mod_cast hK
    have hmod : ((K % k : ℕ) : ℝ) < k := by exact_mod_cast Nat.mod_lt K hk
    have hsum : ((K % k : ℕ) : ℝ) + (k : ℝ) * ((K / k : ℕ) : ℝ) = K := by
      exact_mod_cast Nat.mod_add_div K k
    have hlow : (K : ℝ) / k ≤ ((K / k : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hkR).2 (by nlinarith)
    rw [← one_div, sub_div' hKR.ne', div_le_div_iff_of_pos_right hKR]
    simpa [one_div, inv_mul_eq_div, sub_le_iff_le_add] using hlow
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have hKR : 0 < (K : ℝ) := by exact_mod_cast hK
    rw [div_le_div_iff₀ hKR hkR, one_mul]
    exact_mod_cast Nat.div_mul_le_self K k

private theorem ratio_nonneg (g : ℕ → ℕ) (k : ℕ) : 0 ≤ ratio g k := by
  unfold ratio
  positivity

private theorem ratio_upper {g : ℕ → ℕ} (hu : RankUpper g) {k : ℕ} (hk : 0 < k) :
    ratio g k ≤ 2 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [ratio, div_le_iff₀ hkR]
  exact_mod_cast hu k hk

private theorem ratio_bddAbove {g : ℕ → ℕ} (hu : RankUpper g) :
    atTop.IsBoundedUnder (· ≤ ·) (ratio g) :=
  ⟨2, (eventually_ge_atTop 1).mono fun _ hk => ratio_upper hu hk⟩

private theorem ratio_bddBelow (g : ℕ → ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (ratio g) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (ratio_nonneg g))⟩

/-- The first limit passage in the proof of Theorem 3. -/
theorem corrected_le_fixedLimit {r : ℕ} {F : ℕ → ℕ → ℕ} {w : ℕ}
    (hb : FiniteBound r F) (hu : RankUpper (F w)) {k : ℕ} (hw : 0 < w) (hk : 0 < k) :
    ((F w k : ℝ) - (r.choose (r / 2) : ℝ) * w) / k ≤ fixedLimit F w := by
  let A : ℝ := (F w k : ℝ) - (r.choose (r / 2) : ℝ) * w
  have ht : Tendsto (fun K : ℕ => ((K / k : ℕ) : ℝ) / K * A) atTop
      (𝓝 (A / (k : ℝ))) := by
    simpa only [one_div, div_eq_mul_inv, mul_comm A, one_mul] using (floor_ratio hk).mul_const A
  apply (le_liminf_iff (ratio_bddAbove hu).isCoboundedUnder_flip (ratio_bddBelow (F w))).2
  intro b hba
  filter_upwards [(tendsto_order.1 ht).1 b hba, eventually_ge_atTop k] with K hK hge
  have hKR : 0 < (K : ℝ) := by exact_mod_cast hk.trans_le hge
  apply hK.trans_le
  rw [div_mul_eq_mul_div, ratio, div_le_div_iff_of_pos_right hKR]
  have h := hb w k K hw hk hge
  dsimp [A] at *
  linarith

/-- The pointwise estimate, valid even when the budget varies with rank. -/
theorem ratio_le_fixedLimit_add_loss {r : ℕ} {F : ℕ → ℕ → ℕ} {w : ℕ}
    (hb : FiniteBound r F) (hu : RankUpper (F w)) {k : ℕ} (hw : 0 < w) (hk : 0 < k) :
    ratio (F w) k ≤ fixedLimit F w + (r.choose (r / 2) : ℝ) * ((w : ℝ) / k) := by
  have h := corrected_le_fixedLimit hb hu hw hk
  rw [sub_div] at h
  unfold ratio
  rw [← mul_div_assoc]
  linarith

private theorem fixed_loss_tendsto_zero (r w : ℕ) :
    Tendsto (fun k : ℕ => (r.choose (r / 2) : ℝ) * ((w : ℝ) / k)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, ← mul_assoc, mul_zero] using
    inv_rank.const_mul ((r.choose (r / 2) : ℝ) * w)

/-- Convergence at every fixed positive budget, the first part of Theorem 3. -/
theorem tendsto_fixed {r w : ℕ} {F : ℕ → ℕ → ℕ}
    (hb : FiniteBound r F) (hu : RankUpper (F w)) (hw : 0 < w) :
    Tendsto (ratio (F w)) atTop (𝓝 (fixedLimit F w)) := by
  have ht : Tendsto (fun k : ℕ => fixedLimit F w +
      (r.choose (r / 2) : ℝ) * ((w : ℝ) / k)) atTop (𝓝 (fixedLimit F w)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (fixed_loss_tendsto_zero r w)
  have hlo := ratio_bddBelow (F w)
  have hhi := ratio_bddAbove hu
  refine tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hhi hlo
  apply (limsup_le_iff hlo.isCoboundedUnder_flip hhi).2
  intro b h
  filter_upwards [(tendsto_order.1 ht).2 b h, eventually_ge_atTop (1 : ℕ)] with k hk hpos
  exact (ratio_le_fixedLimit_add_loss hb hu hw hpos).trans_lt hk

/-- The complete-layer estimate makes the limit at least 1/(r-1). -/
theorem fixedLimit_pos {r w : ℕ} {F : ℕ → ℕ → ℕ}
    (hr : 3 ≤ r) (hb : FiniteBound r F) (hu : RankUpper (F w))
    (hl : CompleteLayerLower r F) (hw : 0 < w) :
    0 < fixedLimit F w := by
  have hd : 0 < r - 1 := by omega
  have hdR : 0 < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hd
  refine (one_div_pos.mpr hdR).trans_le
    (le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_fixed hb hu hw) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hmod := Nat.mod_lt (k - 1) hd
  have hdiv := Nat.mod_add_div (k - 1) (r - 1)
  have hK : k ≤ (r - 1) * ((k - 1) / (r - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h := hK.trans (Nat.mul_le_mul_left (r - 1) (hl w k hw hk))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [ratio, div_le_div_iff₀ hdR hkR, one_mul, mul_comm (F w k : ℝ)]
  exact_mod_cast h

private theorem fixedLimits_bddAbove {r : ℕ} {F : ℕ → ℕ → ℕ}
    (hb : FiniteBound r F) (hu : ∀ w, 0 < w → RankUpper (F w)) :
    BddAbove (range fun w : {w : ℕ // 0 < w} => fixedLimit F w) := by
  use 2
  rintro _ ⟨w, rfl⟩
  apply le_of_tendsto (tendsto_fixed hb (hu w w.property) w.property)
  exact (eventually_ge_atTop 1).mono fun _ hk => ratio_upper (hu w w.property) hk

private theorem eventually_lt_of_lt_commonLimit {r : ℕ} {F : ℕ → ℕ → ℕ} {u : ℕ → ℝ}
    (hb : FiniteBound r F) (hu : ∀ w, 0 < w → RankUpper (F w))
    (hdom : ∀ w, 0 < w → ∀ᶠ k in atTop, ratio (F w) k ≤ u k)
    {a : ℝ} (ha : a < commonLimit F) : ∀ᶠ k in atTop, a < u k := by
  obtain ⟨w, hw⟩ : ∃ w : {w : ℕ // 0 < w}, a < fixedLimit F w := by
    by_contra! h
    exact ha.not_ge (ciSup_le h)
  filter_upwards [(tendsto_order.1 (tendsto_fixed hb (hu w w.property) w.property)).1 a hw,
    hdom w w.property] with k hk hdomk
  exact hk.trans_le hdomk

/-- Every positive diverging sublinear budget has the same limit (Theorem 3). -/
theorem tendsto_growing {r : ℕ} {F : ℕ → ℕ → ℕ}
    (hb : FiniteBound r F) (hu : ∀ w, 0 < w → RankUpper (F w))
    (hm : BudgetMonotone F) (W : ℕ → ℕ) (hpos : ∀ k, 0 < k → 0 < W k)
    (hdiv : Tendsto W atTop atTop) (hsub : Tendsto (ratio W) atTop (𝓝 0)) :
    Tendsto (fun k => ratio (F (W k)) k) atTop (𝓝 (commonLimit F)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · apply eventually_lt_of_lt_commonLimit hb hu _ ha
    intro w hw
    filter_upwards [hdiv.eventually (eventually_ge_atTop w), eventually_ge_atTop (1 : ℕ)]
      with k hkw hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm k w (W k) hk hw hkw) (by positivity)
  · have ht : Tendsto (fun k => commonLimit F + (r.choose (r / 2) : ℝ) * ratio W k)
        atTop (𝓝 (commonLimit F)) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (hsub.const_mul (r.choose (r / 2) : ℝ))
    filter_upwards [(tendsto_order.1 ht).2 b hb', eventually_ge_atTop (1 : ℕ)] with k hbk hk
    have hw := hpos k hk
    have hle : fixedLimit F (W k) ≤ commonLimit F :=
      le_ciSup (fixedLimits_bddAbove hb hu) ⟨W k, hw⟩
    exact ((ratio_le_fixedLimit_add_loss hb (hu _ hw) hw hk).trans
      (add_le_add_left hle _)).trans_lt hbk

/-- Corollary 4. T records the transversal numbers of the given families.
The hypothesis T j ≤ F (W j) (K j) is their admissibility for that maximum. -/
theorem tendsto_unrestricted {r : ℕ} {F : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (hb : FiniteBound r F) (hu : ∀ w, 0 < w → RankUpper (F w))
    (huf : RankUpper f) (hdom : ∀ w k, 0 < w → 0 < k → F w k ≤ f k)
    (K W T : ℕ → ℕ) (hW : ∀ j, 0 < K j → 0 < W j)
    (hK : Tendsto K atTop atTop)
    (hsub : Tendsto (fun j => (W j : ℝ) / (K j : ℝ)) atTop (𝓝 0))
    (hT : ∀ j, 0 < K j → T j ≤ F (W j) (K j))
    (hnear : Tendsto (fun j => (T j : ℝ) / (K j : ℝ)) atTop
      (𝓝 (limsup (ratio f) atTop))) :
    Tendsto (ratio f) atTop (𝓝 (commonLimit F)) := by
  have ht : Tendsto (fun j => commonLimit F + (r.choose (r / 2) : ℝ) *
      ((W j : ℝ) / (K j : ℝ))) atTop (𝓝 (commonLimit F)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (hsub.const_mul (r.choose (r / 2) : ℝ))
  have hs : limsup (ratio f) atTop ≤ commonLimit F := by
    apply le_of_tendsto_of_tendsto hnear ht
    filter_upwards [hK.eventually (eventually_ge_atTop (1 : ℕ))] with j hj
    have hw := hW j hj
    have hle : fixedLimit F (W j) ≤ commonLimit F :=
      le_ciSup (fixedLimits_bddAbove hb hu) ⟨W j, hw⟩
    have hratio : (T j : ℝ) / (K j : ℝ) ≤ ratio (F (W j)) (K j) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hT j hj) (by positivity)
    exact (hratio.trans (ratio_le_fixedLimit_add_loss hb (hu _ hw) hw hj)).trans
      (add_le_add_left hle _)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · apply eventually_lt_of_lt_commonLimit hb hu _ ha
    intro w hw
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdom w k hw hk) (by positivity)
  · exact eventually_lt_of_limsup_lt (hs.trans_lt hb') (ratio_bddAbove huf)

end OrderedChains

#print axioms OrderedChains.corrected_le_fixedLimit
#print axioms OrderedChains.ratio_le_fixedLimit_add_loss
#print axioms OrderedChains.tendsto_fixed
#print axioms OrderedChains.fixedLimit_pos
#print axioms OrderedChains.tendsto_growing
#print axioms OrderedChains.tendsto_unrestricted
