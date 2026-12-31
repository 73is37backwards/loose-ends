module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic
public import problems.erdos_0983.lean.phase.OmegaLower
@[expose] public section

namespace Erdos983Intermediate.Param
open Filter Asymptotics
open scoped Topology BigOperators
open Finset

/-- PNT for real thresholds, with fixed tenth relative error. -/
theorem real_pnt_tenth_bounds : ∀ᶠ x : ℝ in atTop,
    (9/10:ℝ)*x ≤ (Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x ∧
    (Nat.primeCounting ⌊x⌋₊:ℝ)*Real.log x ≤ (11/10:ℝ)*x := by
  have he := Nat.isEquivalent_primeCounting.isLittleO.bound (c := (1/10:ℝ)) (by norm_num)
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hl := Real.log_pos hx1
  simp only [Pi.sub_apply,Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity : 0 ≤ x/Real.log x),abs_le] at hx
  constructor
  · apply (div_le_iff₀ hl).mp
    calc
      _ = x/Real.log x - (1/10:ℝ)*(x/Real.log x) := by ring
      _ ≤ _ := by linarith [hx.1]
  · apply (le_div_iff₀ hl).mp
    calc
      _ ≤ x/Real.log x + (1/10:ℝ)*(x/Real.log x) := by linarith [hx.2]
      _ = _ := by ring

/-- For every sufficiently large real x, the half-open band (x/2,x]
contains at least x/(10 log x) primes. -/
theorem real_half_band_lower : ∀ᶠ x:ℝ in atTop,
    (1/10:ℝ)*x/Real.log x ≤
      ((Nat.primeCounting ⌊x⌋₊-Nat.primeCounting ⌊x/2⌋₊:ℕ):ℝ) := by
  have ht : Tendsto (fun x:ℝ => x/2) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using (tendsto_id.const_mul_atTop (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num))
  filter_upwards [real_pnt_tenth_bounds,ht.eventually real_pnt_tenth_bounds,
    Real.tendsto_log_atTop.eventually_ge_atTop 4,eventually_gt_atTop (2:ℝ)] with x hx hhalf hlog hx2
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hhalfLog : (3/4:ℝ)*Real.log x ≤ Real.log (x/2) := by
    rw [Real.log_div hx0.ne' (by norm_num : (2:ℝ)≠0)]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hhalfUpper : (Nat.primeCounting ⌊x/2⌋₊:ℝ)*((3/4:ℝ)*Real.log x) ≤ (11/10:ℝ)*(x/2) :=
    (mul_le_mul_of_nonneg_left hhalfLog (by positivity)).trans hhalf.2
  have hmono : Nat.primeCounting ⌊x/2⌋₊ ≤ Nat.primeCounting ⌊x⌋₊ :=
    Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
  rw [Nat.cast_sub hmono]
  apply (div_le_iff₀ hlog0).mpr
  nlinarith [hx.1,hhalfUpper]

noncomputable def lowerBand (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊) \ (Nat.primesLE ⌊x/2⌋₊)

theorem lowerBand_properties {x : ℝ} (hx : 0 ≤ x) :
    (∀ q ∈ lowerBand x, Nat.Prime q ∧ x/2 < (q:ℝ) ∧ (q:ℝ) ≤ x) ∧
      (lowerBand x).card = Nat.primeCounting ⌊x⌋₊ - Nat.primeCounting ⌊x/2⌋₊ := by
  classical
  constructor
  · intro q hq
    obtain ⟨hQu,hQl⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqu,hqp⟩ := Nat.mem_primesLE.mp hQu
    have hl : ⌊x/2⌋₊ < q := by
      by_contra! h
      exact hQl (Nat.mem_primesLE.mpr ⟨h,hqp⟩)
    exact ⟨hqp,Nat.lt_of_floor_lt hl, (by exact_mod_cast hqu : (q:ℝ)≤(⌊x⌋₊:ℝ)).trans (Nat.floor_le hx)⟩
  · unfold lowerBand
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono (Nat.floor_mono (by linarith))),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

/-- Cofactor support all below n^(1/(2m)), m≥2, ensures the product
is at most sqrt n, with all small primes below sqrt n/2 for large n. -/
theorem small_prime_support_product (n m : ℕ) (hn : 16 < n) (hm : 2 ≤ m)
    (S : Finset ℕ) (hS : S.card = m)
    (hP : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ (n:ℝ)^(1/(2*(m:ℝ)))) :
    0 < ∏ p ∈ S,p ∧
      ((∏ p ∈ S,p : ℕ):ℝ) ≤ (n:ℝ)^(1/2:ℝ) ∧
      (∀ p ∈ S,(p:ℝ) < (n:ℝ)^(1/2:ℝ)/2) := by
  have hnR : (16:ℝ)<n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (0:ℝ)<m := by linarith
  refine ⟨Finset.prod_pos (fun p hp => (hP p hp).1.pos),?_,?_⟩
  · rw [Nat.cast_prod]
    calc
      _ ≤ ((n:ℝ)^(1/(2*(m:ℝ))))^S.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun p hp => by positivity) (fun p hp => (hP p hp).2)
      _ = (n:ℝ)^(1/2:ℝ) := by
        rw [hS,← Real.rpow_mul_natCast hn0.le]
        congr 1
        field_simp [hm0.ne']
  · intro p hp
    have he : (1/(2*(m:ℝ))) ≤ (1/4:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0<2*(m:ℝ))).mpr
      linarith
    have ht' : (n:ℝ)^(1/4:ℝ) < (n:ℝ)^(1/2:ℝ)/2 := by
      have H : (2:ℝ) < (n:ℝ)^(1/4:ℝ) := by
        have H' := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤16) hnR (by norm_num : (0:ℝ)<1/4)
        have e : (16:ℝ)^(1/4:ℝ)=2 := by
          rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
          norm_num
        rw [e] at H'
        exact H'
      have H'' : ((n:ℝ)^(1/4:ℝ))^2 = (n:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_mul_natCast hn0.le]
        norm_num
      nlinarith [mul_pos (show 0<(n:ℝ)^(1/4:ℝ)-2 by linarith) (Real.rpow_pos_of_pos hn0 (1/4:ℝ))]
    exact (hP p hp).2.trans_lt ((Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans_lt ht')

noncomputable def lowerAttachment (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  lowerBand ((n:ℝ)/(∏ p ∈ S,(p:ℝ)))

/-- Uniformly over every cofactor support of size m≥2 in the small-prime
range, the attached large prime band has ≥ n/(10 d log n) primes. -/
theorem lowerAttachment_eventually : ∀ᶠ n : ℕ in atTop,
    ∀ (m : ℕ) (P : Finset ℕ), 2 ≤ m →
      (∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ (n:ℝ)^(1/(2*(m:ℝ)))) →
      ∀ S ∈ P.powersetCard m,
        (∀ q ∈ lowerAttachment n S, Nat.Prime q ∧ q ∉ P ∧ (∏ p ∈ S,p)*q ≤ n) ∧
          ((1/10:ℝ)*(n:ℝ)/Real.log n)/(∏ p ∈ S,(p:ℝ)) ≤ ((lowerAttachment n S).card:ℝ) := by
  obtain ⟨X0,hX0⟩ := Filter.eventually_atTop.mp real_half_band_lower
  have ht := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop X0,eventually_gt_atTop (16:ℕ)] with n hnX hn
  intro m P hm hP S hS
  obtain ⟨hSP,hSc⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨hd,hds,_⟩ := small_prime_support_product n m hn hm S hSc (fun p hp => hP p (hSP hp))
  let d : ℝ := ∏ p ∈ S,(p:ℝ)
  have hdR : 0 < d := by
    change 0 < ∏ p ∈ S,(p:ℝ)
    exact Finset.prod_pos fun p hp => by exact_mod_cast (hP p (hSP hp)).1.pos
  have hdsR : d ≤ (n:ℝ)^(1/2:ℝ) := by simpa only [d,Nat.cast_prod] using hds
  have hnR : (16:ℝ)<n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  let x := (n:ℝ)/d
  have hx0 : 0 < x := div_pos hn0 hdR
  have hsqrt : (n:ℝ)^(1/2:ℝ) ≤ x := by
    apply (le_div_iff₀ hdR).mpr
    have H := mul_le_mul_of_nonneg_left hdsR (Real.rpow_nonneg hn0.le (1/2:ℝ))
    rw [← Real.rpow_add hn0] at H
    norm_num at H
    exact H
  have hxN : x ≤ n := by
    have hd1 : (1:ℝ)≤d := by
      have H : 1 ≤ ∏ p ∈ S,p := hd
      dsimp [d]
      rw [← Nat.cast_prod]
      exact_mod_cast H
    exact (div_le_iff₀ hdR).mpr (by nlinarith)
  have hx1 : 1 < x := (Real.one_lt_rpow (by linarith) (by norm_num : (0:ℝ)<1/2)).trans_le hsqrt
  have hlogx := Real.log_pos hx1
  have hlogN := Real.log_pos (show (1:ℝ)<n by linarith)
  have hB := lowerBand_properties hx0.le
  have hxThresh : X0 ≤ x := hnX.trans hsqrt
  have hcount : (1/10:ℝ)*x/Real.log x ≤ ((lowerBand x).card:ℝ) := by
    rw [hB.2]
    exact hX0 x hxThresh
  constructor
  · intro q hq
    obtain ⟨hqp,hql,hqu⟩ := hB.1 q hq
    have hqP : q ∉ P := by
      intro hp
      -- The scalar upper bound does not depend on S; compare powers directly.
      have hmR : (2:ℝ)≤m := by exact_mod_cast hm
      have he : (1/(2*(m:ℝ))) ≤ (1/4:ℝ) := by
        apply (div_le_iff₀ (by positivity : 0<2*(m:ℝ))).mpr
        linarith
      have H : (2:ℝ)<(n:ℝ)^(1/4:ℝ) := by
        have H' := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤16) hnR (by norm_num : (0:ℝ)<1/4)
        have e : (16:ℝ)^(1/4:ℝ)=2 := by
          rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
          norm_num
        rw [e] at H'
        exact H'
      have H'' : ((n:ℝ)^(1/4:ℝ))^2 = (n:ℝ)^(1/2:ℝ) := by
        rw [← Real.rpow_mul_natCast hn0.le]
        norm_num
      have hbig : (n:ℝ)^(1/4:ℝ) < (n:ℝ)^(1/2:ℝ)/2 := by
        nlinarith [mul_pos (show 0<(n:ℝ)^(1/4:ℝ)-2 by linarith) (Real.rpow_pos_of_pos hn0 (1/4:ℝ))]
      have hqsmall := (hP q hp).2.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) he))
      linarith
    have hprodR : d*(q:ℝ) ≤ n := by
      have H := (le_div_iff₀ hdR).mp hqu
      simpa only [mul_comm] using H
    have hprodN : (∏ p ∈ S,p)*q ≤ n := by
      dsimp [d] at hprodR
      rw [← Nat.cast_prod] at hprodR
      exact_mod_cast hprodR
    exact ⟨hqp,hqP,hprodN⟩
  · change ((1/10:ℝ)*(n:ℝ)/Real.log n)/d ≤ ((lowerBand x).card:ℝ)
    apply le_trans _ hcount
    have hlogs : Real.log x ≤ Real.log n := Real.log_le_log hx0 hxN
    calc
      _ = (1/10:ℝ)*x/Real.log n := by dsimp [x]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlogx hlogs

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param
open Filter Asymptotics Finset
open scoped Topology BigOperators

noncomputable def primeHarmonic (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (1:ℝ)/p

def PublishedTwoSidedMertens : Prop := ∃ C : ℝ, 0 ≤ C ∧
  ∀ n : ℕ, 2 ≤ n → Real.log (Real.log n)-C ≤ primeHarmonic n ∧
    primeHarmonic n ≤ Real.log (Real.log n)+C

noncomputable def lowerSmallPrimes (n m : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊(n:ℝ)^(1/(2*(m:ℝ)))⌋₊) \ (m^2).primesLE

private theorem harmonic_diff_le (a b : ℕ) : primeHarmonic a-primeHarmonic b ≤
    ∑ p ∈ a.primesLE \ b.primesLE, (1:ℝ)/p := by
  have H := Finset.sum_sdiff (Finset.inter_subset_left : a.primesLE ∩ b.primesLE ⊆ a.primesLE)
    (f := fun p : ℕ => (1:ℝ)/p)
  have heq : a.primesLE \ (a.primesLE ∩ b.primesLE) = a.primesLE \ b.primesLE := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [heq] at H
  have J := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : a.primesLE ∩ b.primesLE ⊆ b.primesLE)
    (fun p _ _ => by positivity : ∀ p : ℕ, p ∈ b.primesLE → p ∉ a.primesLE ∩ b.primesLE → 0 ≤ (1:ℝ)/p)
  unfold primeHarmonic
  linarith

/-- The selected support primes have harmonic mass at least a third of
log log n, using only two-sided published Mertens plus elementary estimates. -/
theorem lowerSmallPrimes_mass (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 2 ≤ m n)
    (hcap : ∀ᶠ n in atTop, (m n:ℝ) ≤ (Real.log n)^(3/5:ℝ))
    (hM : PublishedTwoSidedMertens) :
    ∀ᶠ n : ℕ in atTop, Real.log (Real.log n)/3 ≤ ∑ p ∈ lowerSmallPrimes n (m n), (1:ℝ)/p := by
  obtain ⟨C,hC,hM⟩ := hM
  have hc : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hc
  have hL := Real.tendsto_log_atTop.comp hl
  have hr := (tendsto_rpow_atTop (show (0:ℝ)<2/5 by norm_num)).comp hl
  have hratio : Tendsto (fun n:ℕ => Real.log (Real.log (Real.log n))/Real.log (Real.log n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  filter_upwards [hm,hcap,eventually_gt_atTop (2:ℕ),hl.eventually_gt_atTop 1,
    hL.eventually_gt_atTop (60*(C+2)),hr.eventually_ge_atTop 8,
    hratio.eventually (gt_mem_nhds (show (0:ℝ)<1/60 by norm_num))] with n hm hcap hn hl1 hLlarge hrlarge hratio
  change 1 < Real.log (n:ℝ) at hl1
  change 8 ≤ (Real.log (n:ℝ))^(2/5:ℝ) at hrlarge
  let j := m n
  let L := Real.log (Real.log n)
  let U := (n:ℝ)^(1/(2*(j:ℝ)))
  let N := ⌊U⌋₊
  have hnR : (2:ℝ)<n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hjR : (2:ℝ)≤j := by exact_mod_cast hm
  have hj0 : (0:ℝ)<j := by linarith
  have hlogn : 0<Real.log n := by linarith
  have hLpos : 0<L := by
    change 0<Real.log (Real.log n)
    exact Real.log_pos hl1
  have hlogj : Real.log (j:ℝ) ≤ (3/5:ℝ)*L := by
    have H := Real.log_le_log hj0 hcap
    rw [Real.log_rpow hlogn] at H
    exact H
  have hUlog : Real.log U = Real.log n/(2*(j:ℝ)) := by
    dsimp [U]
    rw [Real.log_rpow hn0]
    ring
  have hUlog4 : 4 ≤ Real.log U := by
    rw [hUlog]
    apply (le_div_iff₀ (by positivity : 0<2*(j:ℝ))).mpr
    have H := mul_le_mul_of_nonneg_right hrlarge (Real.rpow_nonneg hlogn.le (3/5:ℝ))
    rw [← Real.rpow_add hlogn] at H
    norm_num at H
    nlinarith [hcap]
  have hU0 : 0<U := Real.rpow_pos_of_pos hn0 _
  have hU4 : 4 ≤ U := by linarith [Real.log_le_sub_one_of_pos hU0]
  have hNfloor := Nat.lt_floor_add_one U
  have hN2 : (2:ℝ)≤N := by change U < (N:ℝ)+1 at hNfloor; linarith
  have hNnat : 2≤N := by exact_mod_cast hN2
  have hNhalf : U/2 ≤ (N:ℝ) := by linarith
  have hNlog : Real.log U/2 ≤ Real.log (N:ℝ) := by
    have H := Real.log_le_log (show 0<U/2 by positivity) hNhalf
    rw [Real.log_div hU0.ne' (by norm_num : (2:ℝ)≠0)] at H
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hNloglog : (2/5:ℝ)*L-2*Real.log 2 ≤ Real.log (Real.log (N:ℝ)) := by
    have H := Real.log_le_log (show 0<Real.log U/2 by linarith) hNlog
    rw [Real.log_div (by linarith : Real.log U≠0) (by norm_num : (2:ℝ)≠0),hUlog,
      Real.log_div hlogn.ne' (by positivity : 2*(j:ℝ)≠0),Real.log_mul (by norm_num : (2:ℝ)≠0) hj0.ne'] at H
    change L- (Real.log 2+Real.log (j:ℝ))-Real.log 2 ≤ _ at H
    linarith
  have hj2 : 2 ≤ j^2 := by nlinarith
  have hlogjpos := Real.log_pos (show (1:ℝ)<j by linarith)
  have hj2loglog : Real.log (Real.log (j^2:ℕ)) ≤ Real.log L+Real.log 2 := by
    rw [Nat.cast_pow,Real.log_pow,show ((2:ℕ):ℝ)=2 by norm_num]
    have H := Real.log_le_log (show 0<2*Real.log (j:ℝ) by positivity)
      (show 2*Real.log (j:ℝ) ≤ 2*L by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hLpos.ne'] at H
    linarith
  have H := harmonic_diff_le N (j^2)
  have HM1 := (hM N hNnat).1
  have HM2 := (hM (j^2) hj2).2
  have hH : (2/5:ℝ)*L-Real.log L-3*Real.log 2-2*C ≤
      ∑ p ∈ lowerSmallPrimes n j, (1:ℝ)/p := by
    change _ ≤ ∑ p ∈ N.primesLE \ (j^2).primesLE, (1:ℝ)/p
    linarith
  have hratio' : Real.log L/L < 1/60 := hratio
  have hlogL : Real.log L < L/60 := by
    have HH := (div_lt_iff₀ hLpos).mp hratio'
    linarith
  change 60*(C+2) < L at hLlarge
  change L/3 ≤ _
  apply le_trans _ hH
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end Erdos983Intermediate.Param

namespace Erdos983Intermediate.Param
open Filter Finset
open scoped Topology BigOperators

/-- Combining the finite weighted-product theorem, Mertens harmonic mass,
and PNT prime attachment gives an explicit lower tail bound. -/
theorem omega_tail_phase_lower (m : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 2 ≤ m n)
    (hcap : ∀ᶠ n in atTop, (m n:ℝ) ≤ (Real.log n)^(3/5:ℝ))
    (hM : PublishedTwoSidedMertens) :
    ∀ᶠ n : ℕ in atTop,
      ((1/10:ℝ)*n/Real.log n)*((Real.log (Real.log n)/4)^(m n)/((m n).factorial:ℝ)) ≤
        (((Icc 1 n).filter (fun a => m n < a.primeFactors.card)).card:ℝ) := by
  have hL : Tendsto (fun n:ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [lowerSmallPrimes_mass m hm hcap hM,lowerAttachment_eventually,
    hm,hL.eventually_ge_atTop 12,eventually_gt_atTop (1:ℕ)] with n hH hAtt hm hL hn
  let P := lowerSmallPrimes n (m n)
  let D := (1/10:ℝ)*n/Real.log n
  let a := (m n:ℝ)^2
  have hmR : (2:ℝ)≤m n := by exact_mod_cast hm
  have hmpos : (0:ℝ)<m n := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hnR : (1:ℝ)<n := by exact_mod_cast hn
  have hD : 0≤D := by dsimp [D]; exact div_nonneg (by positivity) (Real.log_pos hnR).le
  have hP : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ (n:ℝ)^(1/(2*(m n:ℝ))) ∧ a ≤ (p:ℝ) := by
    intro p hp
    obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hub,hprime⟩ := Nat.mem_primesLE.mp hu
    have hlb : (m n)^2 < p := by
      by_contra! h
      exact hl (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
    have hubR : (p:ℝ) ≤ (n:ℝ)^(1/(2*(m n:ℝ))) :=
      (by exact_mod_cast hub : (p:ℝ) ≤ (⌊(n:ℝ)^(1/(2*(m n:ℝ)))⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
    have hlbR : a ≤ (p:ℝ) := by
      dsimp [a]
      exact_mod_cast hlb.le
    exact ⟨hprime,hubR,hlbR⟩
  have hHA : Real.log (Real.log n)/4 ≤ (∑ p ∈ P, (1:ℝ)/p)-(m n:ℝ)/a := by
    have hma : (m n:ℝ)/a ≤ 1 := by
      apply (div_le_iff₀ ha).mpr
      dsimp [a]
      nlinarith [mul_nonneg (show 0≤(m n:ℝ)-1 by linarith) hmpos.le]
    change Real.log (Real.log n)/3 ≤ ∑ p ∈ P, (1:ℝ)/p at hH
    linarith
  have hHnonneg : 0 ≤ (∑ p ∈ P, (1:ℝ)/p)-(m n:ℝ)/a := by linarith
  have H := harmonic_omega_tail_lower P (lowerAttachment n) n (m n) D a ha hD
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩) hHnonneg
    (fun S hS => (hAtt (m n) P hm (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) S hS).1)
    (fun S hS => (hAtt (m n) P hm (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) S hS).2)
  apply le_trans _ H
  apply mul_le_mul_of_nonneg_left _ hD
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) hHA _

end Erdos983Intermediate.Param
