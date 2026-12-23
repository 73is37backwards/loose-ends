module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Finset

namespace PasteczkaHardy

/-- The arithmetic mean of a function on a nonempty finite set. -/
noncomputable def avg {α : Type*} (T : Finset α) (x : α → ℝ) : ℝ :=
  (∑ i ∈ T, x i) / (T.card : ℝ)

/-- The power mean, in the convention of Pasteczka (2015), p.167. -/
noncomputable def powerMean {α : Type*} (T : Finset α) (p : ℝ) (x : α → ℝ) : ℝ :=
  if p=0 then (∏ i ∈ T, x i) ^ (T.card : ℝ)⁻¹ else (avg T (fun i => x i ^ p)) ^ p⁻¹

/-- The original mixed mean, with fallback to the inner power mean at lengths n<k. -/
noncomputable def mixedMean {α : Type*} [DecidableEq α] (T : Finset α) (k : ℕ) (s q : ℝ)
    (x : α → ℝ) : ℝ :=
  if k ≤ T.card then powerMean (T.powersetCard k) s (fun U => powerMean U q x)
  else powerMean T q x

theorem avg_pos {α : Type*} {T : Finset α} (hT : T.Nonempty) {x : α → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) : 0 < avg T x := by
  unfold avg
  exact div_pos (sum_pos hx hT) (by exact_mod_cast hT.card_pos)

theorem avg_nonneg {α : Type*} {T : Finset α} {x : α → ℝ} (hx : ∀ i ∈ T, 0 ≤ x i) :
    0 ≤ avg T x := by
  unfold avg
  exact div_nonneg (sum_nonneg hx) (by positivity)

theorem powerMean_pos {α : Type*} {T : Finset α} (hT : T.Nonempty) (p : ℝ) {x : α → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) : 0 < powerMean T p x := by
  by_cases hp : p=0
  · simp only [powerMean,hp,ite_true]
    exact Real.rpow_pos_of_pos (prod_pos hx) _
  · simp only [powerMean,hp,ite_false]
    exact Real.rpow_pos_of_pos (avg_pos hT fun i hi => Real.rpow_pos_of_pos (hx i hi) _) _

theorem prod_rpow {α : Type*} (T : Finset α) {x : α → ℝ} (hx : ∀ i ∈ T, 0 ≤ x i) (p : ℝ) :
    (∏ i ∈ T, x i) ^ p = ∏ i ∈ T, x i ^ p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
      rw [prod_insert ha, prod_insert ha, Real.mul_rpow (hx a (mem_insert_self ..))]
      · rw [ih (fun i hi => hx i (mem_insert_of_mem hi))]
      · exact prod_nonneg (fun i hi => hx i (mem_insert_of_mem hi))

theorem geometric_as_product {α : Type*} (T : Finset α) {x : α → ℝ} (hx : ∀ i ∈ T, 0 ≤ x i) :
    powerMean T 0 x = ∏ i ∈ T, x i ^ (T.card : ℝ)⁻¹ := by
  rw [powerMean, ite_eq_left rfl, prod_rpow T hx]

/-- Arithmetic-geometric mean applied to the p-th powers. -/
theorem geom_rpow_le_avg {α : Type*} {T : Finset α} (hT : T.Nonempty) (p : ℝ)
    {x : α → ℝ} (hx : ∀ i ∈ T, 0 < x i) :
    (powerMean T 0 x) ^ p ≤ avg T (fun i => x i ^ p) := by
  have hw : (∑ i ∈ T, (T.card : ℝ)⁻¹) = 1 := by
    simp only [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hT.card_ne_zero)
  have H := Real.geom_mean_le_arith_mean_weighted T (fun _ => (T.card : ℝ)⁻¹)
    (fun i => x i ^ p) (fun _ _ => by positivity) hw (fun i hi => Real.rpow_nonneg (hx i hi).le _)
  have he : (powerMean T 0 x) ^ p = ∏ i ∈ T, (x i ^ p) ^ (T.card : ℝ)⁻¹ := by
    rw [geometric_as_product T (fun i hi => (hx i hi).le)]
    rw [prod_rpow T (fun i hi => Real.rpow_nonneg (hx i hi).le _)]
    apply prod_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hx i hi).le, ← Real.rpow_mul (hx i hi).le, mul_comm p]
  rw [he]
  unfold avg
  rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
  exact H

theorem powerMean_le_geometric {α : Type*} {T : Finset α} (hT : T.Nonempty) {q : ℝ}
    (hq : q ≤ 0) {x : α → ℝ} (hx : ∀ i ∈ T, 0 < x i) :
    powerMean T q x ≤ powerMean T 0 x := by
  rcases hq.eq_or_lt with rfl|hq'
  · rfl
  · rw [powerMean,ite_eq_right hq'.ne]
    exact (Real.rpow_inv_le_iff_of_neg
      (avg_pos hT (fun i hi => Real.rpow_pos_of_pos (hx i hi) _))
      (powerMean_pos hT 0 hx) hq').mpr (geom_rpow_le_avg hT q hx)

theorem geometric_le_powerMean {α : Type*} {T : Finset α} (hT : T.Nonempty) {p : ℝ}
    (hp : 0 < p) {x : α → ℝ} (hx : ∀ i ∈ T, 0 < x i) :
    powerMean T 0 x ≤ powerMean T p x := by
  conv_rhs => rw [powerMean, ite_eq_right hp.ne']
  exact (Real.le_rpow_inv_iff_of_pos
    (powerMean_pos hT 0 hx).le (avg_pos hT (fun i hi => Real.rpow_pos_of_pos (hx i hi) _)).le hp).mpr
    (geom_rpow_le_avg hT p hx)

theorem powerMean_mono_pos {α : Type*} (T : Finset α) {p : ℝ} (hp : 0 < p) {x y : α → ℝ}
    (hx : ∀ i ∈ T, 0 ≤ x i) (hxy : ∀ i ∈ T, x i ≤ y i) : powerMean T p x ≤ powerMean T p y := by
  simp only [powerMean,ite_eq_right hp.ne']
  apply Real.rpow_le_rpow (avg_nonneg fun i hi => Real.rpow_nonneg (hx i hi) _) _ (inv_nonneg.mpr hp.le)
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun i hi => Real.rpow_le_rpow (hx i hi) (hxy i hi) hp.le)

theorem mixedMean_pos {α : Type*} [DecidableEq α] {T : Finset α} (hT : T.Nonempty)
    {k : ℕ} (hk : 0 < k) (s q : ℝ) {x : α → ℝ} (hx : ∀ i ∈ T, 0 < x i) :
    0 < mixedMean T k s q x := by
  unfold mixedMean
  split_ifs with h
  · apply powerMean_pos (powersetCard_nonempty.mpr h)
    intro U hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    exact powerMean_pos (card_pos.mp (hcard ▸ hk)) q (fun i hi => hx i (hsub hi))
  · exact powerMean_pos hT q hx

/-- With s>0, the outer geometric inner mean is the normalized k-th elementary
symmetric polynomial in the transformed inputs, followed by the 1/s power. -/
theorem mixed_zero_formula {α : Type*} [DecidableEq α] {T : Finset α} {k : ℕ}
    (_hk : 0 < k) (hkn : k ≤ T.card) {s : ℝ} (hs : 0 < s) {x : α → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) :
    mixedMean T k s 0 x = (avg (T.powersetCard k) (fun U => ∏ i ∈ U, x i ^ (s/(k:ℝ)))) ^ s⁻¹ := by
  rw [mixedMean,ite_eq_left hkn]
  simp only [powerMean,ite_eq_right hs.ne',ite_true]
  congr 1
  unfold avg
  congr 1
  apply sum_congr rfl
  intro U hU
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
  change ((∏ i ∈ U, x i) ^ (U.card : ℝ)⁻¹) ^ s = ∏ i ∈ U, x i ^ (s/(k:ℝ))
  rw [← Real.rpow_mul (prod_nonneg fun i hi => (hx i (hsub hi)).le)]
  rw [hcard,prod_rpow U (fun i hi => (hx i (hsub hi)).le)]
  congr 1
  funext i
  rw [div_eq_mul_inv,mul_comm]

/-- Classical Maclaurin inequality, written for a finite set and the k-th mean.
It is an explicit premise rather than an axiom declaration. -/
def Maclaurin : Prop := ∀ (T : Finset ℕ) (k : ℕ), 0 < k → k ≤ T.card →
  ∀ y : ℕ → ℝ, (∀ i ∈ T, 0 ≤ y i) →
    avg (T.powersetCard k) (fun U => ∏ i ∈ U, y i) ≤ (avg T y)^k

/-- The sharp pointwise majorization by the (s/k)-power mean. -/
theorem mixed_le_powerMean (hMac : Maclaurin) {T : Finset ℕ} (hT : T.Nonempty)
    {k : ℕ} (hk : 0 < k) {s q : ℝ} (hs : 0 < s) (hq : q ≤ 0) {x : ℕ → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) : mixedMean T k s q x ≤ powerMean T (s/(k:ℝ)) x := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < s/(k:ℝ) := div_pos hs hkR
  by_cases hkn : k ≤ T.card
  · have H : mixedMean T k s q x ≤ mixedMean T k s 0 x := by
      simp only [mixedMean,ite_eq_left hkn]
      apply powerMean_mono_pos _ hs
      · intro U hU
        obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
        exact (powerMean_pos (card_pos.mp (hcard ▸ hk)) q (fun i hi => hx i (hsub hi))).le
      · intro U hU
        obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
        exact powerMean_le_geometric (card_pos.mp (hcard ▸ hk)) hq (fun i hi => hx i (hsub hi))
    refine H.trans ?_
    rw [mixed_zero_formula hk hkn hs hx]
    have he := hMac T k hk hkn (fun i => x i ^ (s/(k:ℝ))) (fun i hi => Real.rpow_nonneg (hx i hi).le _)
    have hp' : 0 ≤ avg (T.powersetCard k) (fun U => ∏ i ∈ U, x i ^ (s/(k:ℝ))) :=
      avg_nonneg (fun U hU => prod_nonneg fun i hi => Real.rpow_nonneg
        (hx i ((mem_powersetCard.mp hU).1 hi)).le _)
    refine (Real.rpow_le_rpow hp' he (inv_nonneg.mpr hs.le)).trans_eq ?_
    rw [powerMean,ite_eq_right hp.ne',← Real.rpow_natCast,
      ← Real.rpow_mul (avg_pos hT (fun i hi => Real.rpow_pos_of_pos (hx i hi) _)).le]
    congr 1
    field_simp [hkR.ne',hs.ne']
  · rw [mixedMean,ite_eq_right hkn]
    exact (powerMean_le_geometric hT hq hx).trans (geometric_le_powerMean hT hp hx)

/-- Prefix index n=0 corresponds to the first element (a_1 in the paper). -/
noncomputable def prefixPowerMean (p : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  powerMean (range (n+1)) p x

noncomputable def prefixMixedMean (k : ℕ) (s q : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  mixedMean (range (n+1)) k s q x

/-- The classical Hardy–Landau inequality (Landau, 1926) (also stated on p.168 of Pasteczka 2015).
Both summability and the precise sharp upper constant are included. -/
def HardyLandau : Prop := ∀ p : ℝ, 0 < p → p < 1 → ∀ x : ℕ → ℝ,
  (∀ i, 0 < x i) → Summable x →
  Summable (prefixPowerMean p x) ∧
  (∑' n, prefixPowerMean p x n) ≤ (1-p)^(-p⁻¹) * (∑' n, x n)

/-- The parameter range left open in Pasteczka (2015), §3.1 p.172, is Hardy.
Maclaurin and Hardy–Landau enter as named, explicit classical premises. -/
theorem remaining_cases_hardy (hMac : Maclaurin) (hHardy : HardyLandau)
    {k : ℕ} (hk : 2 ≤ k) {s q : ℝ} (hs₁ : 1 < s) (hsk : s < k) (hq : q ≤ 0)
    (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (hSum : Summable x) :
    Summable (prefixMixedMean k s q x) ∧
    (∑' n, prefixMixedMean k s q x n) ≤ (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹) * (∑' n, x n) := by
  have hkN : 0 < k := by omega
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hkN
  have hs : 0 < s := by linarith
  have hp : 0 < s/(k:ℝ) := div_pos hs hkR
  have hp₁ : s/(k:ℝ)<1 := (div_lt_iff₀ hkR).mpr (by simpa using hsk)
  obtain ⟨hS,hB⟩ := hHardy (s/(k:ℝ)) hp hp₁ x hx hSum
  have hnon (n : ℕ) : 0 ≤ prefixMixedMean k s q x n :=
    (mixedMean_pos (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) hkN s q (fun i _ => hx i)).le
  have hle (n : ℕ) : prefixMixedMean k s q x n ≤ prefixPowerMean (s/(k:ℝ)) x n :=
    mixed_le_powerMean hMac (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) hkN hs hq (fun i _ => hx i)
  have hM : Summable (prefixMixedMean k s q x) := Summable.of_nonneg_of_le hnon hle hS
  exact ⟨hM,(hM.tsum_le_tsum hle hS).trans hB⟩

end PasteczkaHardy
