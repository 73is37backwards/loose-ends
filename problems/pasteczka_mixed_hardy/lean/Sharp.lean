module

public import problems.pasteczka_mixed_hardy.lean.Landau
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Finset Filter

namespace PasteczkaHardy

/-- The same marked-subset identity, by first fixing the smaller subset. -/
theorem elem_step_outside (T : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) :
    (k+1:ℝ) * elem T (k+1) y =
      ∑ U ∈ T.powersetCard k, (∏ j ∈ U, y j)*(∑ i ∈ T\U, y i) := by
  classical
  rw [elem_marked]
  simp only [elem,mul_sum,sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,U⟩ hp
    obtain ⟨hi,hU⟩ := mem_sigma.mp hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨fun a ha => mem_of_mem_erase (hsub ha),hcard⟩,
      mem_sdiff.mpr ⟨hi,fun hh => notMem_erase i T (hsub hh)⟩⟩
  · rintro ⟨i,U⟩ _ ⟨j,V⟩ _ he
    cases he
    rfl
  · rintro ⟨U,i⟩ hp
    obtain ⟨hU,hi⟩ := mem_sigma.mp hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    obtain ⟨hi',hnot⟩ := mem_sdiff.mp hi
    refine ⟨⟨i,U⟩, mem_sigma.mpr ⟨hi',mem_powersetCard.mpr ⟨?_,hcard⟩⟩,rfl⟩
    intro a ha
    change a ∈ U at ha
    exact mem_erase.mpr ⟨fun he => hnot (by simpa [he] using ha),hsub ha⟩
  · rintro ⟨i,U⟩ _
    exact mul_comm _ _

/-- Quantitative lower estimate for elementary symmetric sums of bounded
inputs. It avoids any asymptotic collision argument. -/
theorem elem_lower {T : Finset ℕ} (k : ℕ) {y : ℕ → ℝ} (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ 1)
    (hS : (k:ℝ) ≤ ∑ i ∈ T, y i) :
    (∑ i ∈ T, y i - (k:ℝ))^k ≤ (k.factorial:ℝ)*elem T k y := by
  let S := ∑ i ∈ T, y i
  let b := S-(k:ℝ)
  have hb : 0 ≤ b := sub_nonneg.mpr hS
  have H (j : ℕ) (hj : j ≤ k) : b^j ≤ (j.factorial:ℝ)*elem T j y := by
    induction j with
    | zero => simp [elem_zero]
    | succ j ih =>
        have hstep : b*elem T j y ≤ (j+1:ℝ)*elem T (j+1) y := by
          rw [elem_step_outside,elem,mul_sum]
          apply sum_le_sum
          intro U hU
          obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
          have hu : ∑ i ∈ U, y i ≤ (j:ℝ) := by
            have H := sum_le_sum (s:=U) fun i hi => (hy i (hsub hi)).2
            simpa [hcard] using H
          have he : ∑ i ∈ T\U, y i = S-∑ i ∈ U, y i := by
            have H := sum_sdiff hsub (f:=y)
            change (∑ i ∈ T\U, y i) + (∑ i ∈ U, y i) = S at H
            linarith
          rw [mul_comm b, he]
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i hi => (hy i (hsub hi)).1)
          have hj' : (j:ℝ) ≤ k := by exact_mod_cast (show j≤k by omega)
          change S-(k:ℝ) ≤ S-∑ i ∈ U, y i
          linarith
        have h0 := mul_le_mul_of_nonneg_right (ih (by omega)) hb
        have h1 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (j.factorial:ℝ))
        rw [pow_succ]
        calc
          _ ≤ (j.factorial:ℝ)*elem T j y*b := h0
          _ = (j.factorial:ℝ)*(b*elem T j y) := by ring
          _ ≤ _ := h1.trans_eq (by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]; ring)
  exact H k le_rfl

theorem avg_elem_lower {T : Finset ℕ} (k : ℕ) (hk : k≤T.card) (hT : T.Nonempty)
    {y : ℕ → ℝ} (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ 1) (hS : (k:ℝ) ≤ ∑ i ∈ T, y i) :
    (((∑ i ∈ T, y i)-(k:ℝ))/(T.card:ℝ))^k ≤ avg (T.powersetCard k) (fun U => ∏ i ∈ U, y i) := by
  have hc : 0 < (T.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hn : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have H : (T.card.choose k:ℝ)*(k.factorial:ℝ) ≤ (T.card:ℝ)^k := by
    have HN : T.card.choose k*k.factorial ≤ T.card^k := by
      rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast HN
  have hL := elem_lower k hy hS
  have hE := elem_nonneg k (fun i hi => (hy i hi).1)
  rw [div_pow,avg,card_powersetCard]
  change ((∑ i ∈ T, y i)-↑k)^k/(T.card:ℝ)^k ≤ elem T k y/(T.card.choose k:ℝ)
  apply (div_le_div_iff₀ (pow_pos hn _) hc).mpr
  calc
    _ ≤ (k.factorial:ℝ)*elem T k y*(T.card.choose k:ℝ) := mul_le_mul_of_nonneg_right hL hc.le
    _ = elem T k y*((T.card.choose k:ℝ)*(k.factorial:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H hE

/-- A direct lower bound for the partial sums of i^(-p). -/
theorem harmonic_power_lower {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (((n:ℝ)+1)^(1-p)-1)/(1-p) ≤ ∑ i ∈ range n, ((i:ℝ)+1)^(-p) := by
  have h : 0 < 1-p := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
      have hn : 0 < (n:ℝ)+1 := by positivity
      have hd := (Real.hasDerivAt_rpow_const (p:=1-p) (Or.inl hn.ne'))
      have H := (Real.concaveOn_rpow h.le (by linarith : 1-p≤1)).neg.le_slope_of_hasDerivAt
        (show (n:ℝ)+1 ∈ Set.Ici 0 from hn.le)
        (show (n:ℝ)+2 ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
        (by linarith : (n:ℝ)+1 < (n:ℝ)+2) hd.neg
      simp only [slope,smul_eq_mul,Pi.neg_apply,vsub_eq_sub] at H
      have he : ((n:ℝ)+2)-((n:ℝ)+1) = 1 := by ring
      rw [he,inv_one,one_mul,show 1-p-1 = -p by ring] at H
      have H' : (((n:ℝ)+2)^(1-p)-((n:ℝ)+1)^(1-p))/(1-p) ≤ ((n:ℝ)+1)^(-p) := by
        apply (div_le_iff₀ h).mpr
        linarith
      rw [sum_range_succ,Nat.cast_succ]
      have he' : ((n:ℝ)+1)+1=(n:ℝ)+2 := by ring
      rw [he',sub_div] at ⊢
      rw [sub_div] at H' ih
      linarith

noncomputable def harmonic (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹

theorem harmonic_pos (i : ℕ) : 0 < harmonic i := by unfold harmonic; positivity

/-- Every constant below the sharp bound is eventually attained from below
on the harmonic test sequence. -/
theorem harmonic_eventual_lower {k : ℕ} (hk : 0 < k) {s c : ℝ} (hs : 0 < s) (hsk : s < k)
    (hc : 0 < c) (hc' : c < (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹)) :
    ∀ᶠ n in atTop, c*harmonic n ≤ prefixMixedMean k s 0 harmonic n := by
  let p := s/(k:ℝ)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < p := div_pos hs hkR
  have hp1 : p < 1 := (div_lt_iff₀ hkR).mpr (by simpa using hsk)
  have h1p : 0 < 1-p := by linarith
  have hcp : c^p < (1-p)⁻¹ := by
    have H := Real.rpow_lt_rpow hc.le hc' hp
    change c^p < ((1-p)^(-p⁻¹))^p at H
    rw [← Real.rpow_mul h1p.le,show -p⁻¹*p = -1 by field_simp [hp.ne'],Real.rpow_neg_one] at H
    exact H
  have hD : 0 < (1-p)⁻¹-c^p := sub_pos.mpr hcp
  have htend : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(1-p)) atTop atTop :=
    (tendsto_rpow_atTop h1p).comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hevent : ∀ᶠ n : ℕ in atTop, ((1-p)⁻¹ + (k:ℝ))/((1-p)⁻¹-c^p) ≤ ((n:ℝ)+1)^(1-p) :=
    (tendsto_atTop.1 htend) _
  filter_upwards [hevent,eventually_ge_atTop k] with n hn hnk
  let T := range (n+1)
  let y (i : ℕ) := harmonic i ^ p
  have hnR : 0 < (n:ℝ)+1 := by positivity
  have hTy (i : ℕ) : y i = ((i:ℝ)+1)^(-p) := by
    change (((i:ℝ)+1)⁻¹)^p = _
    rw [← Real.rpow_neg_one,← Real.rpow_mul (by positivity),neg_one_mul]
  have hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ 1 := by
    intro i hi
    constructor
    · exact Real.rpow_nonneg (harmonic_pos i).le _
    · rw [hTy]
      conv_rhs => rw [← Real.one_rpow (-p)]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by linarith)
  have hS : c^p*((n:ℝ)+1)^(1-p) ≤ (∑ i ∈ T,y i)-k := by
    have H := harmonic_power_lower hp hp1 (n+1)
    have heq : (((n:ℝ)+1)^ (1-p)-1)/(1-p) ≤
        (((n:ℝ)+1+1)^(1-p)-1)/(1-p) := by
      apply div_le_div_of_nonneg_right _ h1p.le
      exact sub_le_sub_right (Real.rpow_le_rpow hnR.le (by linarith) h1p.le) _
    simp only [Nat.cast_succ] at H
    have H' := heq.trans H
    simp only [T,hTy]
    have hn' := (div_le_iff₀ hD).mp hn
    simp only [div_eq_mul_inv] at H'
    linarith
  have hS' : (k:ℝ) ≤ ∑ i ∈ T,y i := by
    have H := mul_nonneg (Real.rpow_nonneg hc.le p) (Real.rpow_nonneg hnR.le (1-p))
    linarith
  have hT : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  have hkn : k ≤ T.card := by simp [T]; omega
  have H := avg_elem_lower k hkn hT hy hS'
  have hB : c^p*((n:ℝ)+1)^(1-p)/((n:ℝ)+1) ≤ ((∑ i ∈ T,y i)-(k:ℝ))/(T.card:ℝ) := by
    simp only [T,card_range,Nat.cast_succ]
    exact div_le_div_of_nonneg_right hS hnR.le
  have heq : c^p*((n:ℝ)+1)^(1-p)/((n:ℝ)+1) = (c*harmonic n)^p := by
    rw [harmonic,Real.mul_rpow hc.le (by positivity)]
    rw [← Real.rpow_neg_one,← Real.rpow_mul hnR.le,neg_one_mul]
    rw [mul_div_assoc]
    congr 1
    nth_rewrite 2 [← Real.rpow_one ((n:ℝ)+1)]
    rw [← Real.rpow_sub hnR,show 1-p-1=-p by ring]
  rw [heq] at hB
  have hL := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg hc.le (harmonic_pos n).le) _) hB k
  have hF := hL.trans H
  rw [← Real.rpow_natCast,← Real.rpow_mul (mul_nonneg hc.le (harmonic_pos n).le)] at hF
  have hpk : p*(k:ℝ)=s := by dsimp [p]; field_simp
  rw [hpk] at hF
  have hge : 0≤avg (T.powersetCard k) (fun U => ∏ i∈U,y i) :=
    avg_nonneg fun U hU => prod_nonneg fun i hi => (hy i ((mem_powersetCard.mp hU).1 hi)).1
  have hFin := (Real.le_rpow_inv_iff_of_pos (mul_nonneg hc.le (harmonic_pos n).le) hge hs).mpr hF
  rw [prefixMixedMean,mixed_zero_formula hk hkn hs (fun i _ => harmonic_pos i)]
  exact hFin

/-- Means depend only on the specified finitely many coordinates. -/
theorem powerMean_congr {α : Type*} (T : Finset α) (p : ℝ) {x z : α → ℝ}
    (h : ∀ i ∈ T, x i=z i) : powerMean T p x=powerMean T p z := by
  by_cases hp : p=0
  · simp only [powerMean,hp,ite_true]
    rw [prod_congr rfl h]
  · simp only [powerMean,hp,ite_false,avg]
    congr 2
    exact sum_congr rfl (fun i hi => by rw [h i hi])

theorem mixedMean_congr {T : Finset ℕ} (k : ℕ) (s q : ℝ) {x z : ℕ → ℝ}
    (h : ∀ i ∈ T, x i=z i) : mixedMean T k s q x=mixedMean T k s q z := by
  unfold mixedMean
  split_ifs
  · apply powerMean_congr
    intro U hU
    exact powerMean_congr U q (fun i hi => h i ((mem_powersetCard.mp hU).1 hi))
  · exact powerMean_congr T q h

/-- The harmonic test series diverges, while its pointwise square converges. -/
theorem harmonic_nonsummable : ¬Summable harmonic := by
  intro h
  apply Real.not_summable_natCast_inv
  refine (summable_nat_add_iff (f:=fun i : ℕ => (i:ℝ)⁻¹) 1).mp ?_
  change Summable (fun n : ℕ => ((n:ℝ)+1)⁻¹) at h
  simpa only [Nat.cast_succ] using h

theorem harmonic_square_summable : Summable (fun i => (harmonic i)^2) := by
  have H := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^(-2:ℝ)) 1).mpr
    (Real.summable_nat_rpow.mpr (by norm_num))
  convert H using 1
  ext n
  rw [harmonic,inv_pow,Nat.cast_succ,Real.rpow_neg (by positivity),Real.rpow_two]

noncomputable def truncHarmonic (N i : ℕ) : ℝ := if i<N then harmonic i else (harmonic i)^2

theorem truncHarmonic_pos (N i : ℕ) : 0 < truncHarmonic N i := by
  unfold truncHarmonic
  split_ifs
  · exact harmonic_pos i
  · exact pow_pos (harmonic_pos i) _

theorem truncHarmonic_summable (N : ℕ) : Summable (truncHarmonic N) :=
  harmonic_square_summable.congr_atTop ((eventually_ge_atTop N).mono (fun i hi => by simp [truncHarmonic,not_lt.mpr hi]))

theorem truncHarmonic_sum_bound (N : ℕ) :
    ∑' i, truncHarmonic N i ≤ (∑ i ∈ range N, harmonic i)+∑' i, (harmonic i)^2 := by
  have h := (truncHarmonic_summable N).sum_add_tsum_nat_add N
  rw [← h]
  have he : (∑ i ∈ range N, truncHarmonic N i) = ∑ i ∈ range N, harmonic i := by
    apply sum_congr rfl
    intro i hi
    simp [truncHarmonic, mem_range.mp hi]
  rw [he]
  have he' : (fun i : ℕ => truncHarmonic N (i+N)) = fun i => (harmonic (i+N))^2 := by
    ext i; simp [truncHarmonic]
  rw [he']
  have hS := harmonic_square_summable.sum_add_tsum_nat_add N
  have H : 0 ≤ ∑ i ∈ range N, (harmonic i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- An admissible upper Hardy constant; summability of the output is included. -/
def IsHardyBound (k : ℕ) (s q C : ℝ) : Prop := ∀ x : ℕ → ℝ,
  (∀ i, 0 < x i) → Summable x →
  Summable (prefixMixedMean k s q x) ∧ (∑' n, prefixMixedMean k s q x n) ≤ C*(∑' n, x n)

/-- No smaller positive constant than the upper bound works at q=0. -/
theorem sharp_zero_lower {k : ℕ} (hk : 0 < k) {s C : ℝ} (hs : 0 < s) (hsk : s < k)
    (hC : IsHardyBound k s 0 C) : (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹) ≤ C := by
  by_contra! hsmall
  let K := (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹)
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp1 : s/(k:ℝ)<1 := (div_lt_iff₀ hkR).mpr (by simpa using hsk)
  have hK : 0 < K := Real.rpow_pos_of_pos (by linarith) _
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hCC₀ : C ≤ C₀ := le_max_left _ _
  have hC₀K : C₀ < K := max_lt hsmall hK
  let c := (C₀+K)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcK : c < K := by dsimp [c]; linarith
  have hcC₀ : C₀ < c := by dsimp [c]; linarith
  obtain ⟨m,hm⟩ := eventually_atTop.mp (harmonic_eventual_lower hk hs hsk hc hcK)
  let B := c*(∑ n ∈ range m, harmonic n)+C₀*(∑' n, (harmonic n)^2)
  have H (N : ℕ) : ∑ i ∈ range N, harmonic i ≤ B/(c-C₀) := by
    let x := truncHarmonic N
    obtain ⟨hSum,hBound⟩ := hC x (truncHarmonic_pos N) (truncHarmonic_summable N)
    have hSumPos : 0 ≤ ∑' i, x i := tsum_nonneg fun i => (truncHarmonic_pos N i).le
    have hB := hBound.trans (mul_le_mul_of_nonneg_right hCC₀ hSumPos)
    have hB' := hB.trans (mul_le_mul_of_nonneg_left (truncHarmonic_sum_bound N) hC₀)
    have hM (i : ℕ) : 0 ≤ prefixMixedMean k s 0 x i :=
      (mixedMean_pos (show (range (i+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
        hk s 0 (fun j _ => truncHarmonic_pos N j)).le
    have hEq (n : ℕ) (hn : n<N) : prefixMixedMean k s 0 x n=prefixMixedMean k s 0 harmonic n := by
      apply mixedMean_congr
      intro i hi
      have hi' : i<N := by have := mem_range.mp hi; omega
      simp [x,truncHarmonic,hi']
    have hpoint (i : ℕ) (hi : i ∈ range N) : c*harmonic i ≤ prefixMixedMean k s 0 x i +
        (if i<m then c*harmonic i else 0) := by
      by_cases him : i<m
      · rw [ite_eq_left him]; linarith [hM i]
      · rw [ite_eq_right him,add_zero,hEq i (mem_range.mp hi)]
        exact hm i (by omega)
    have h1 := sum_le_sum (s:=range N) hpoint
    rw [← mul_sum,sum_add_distrib] at h1
    have h₂ : (∑ i ∈ range N, if i<m then c*harmonic i else 0) ≤ c*∑ i ∈ range m, harmonic i := by
      rw [← sum_filter,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_range.mpr (mem_filter.mp hi).2
      · exact fun i _ _ => (harmonic_pos i).le
    have h₃ := hSum.sum_le_tsum (range N) (fun i _ => hM i)
    have hC' : 0 < c-C₀ := sub_pos.mpr hcC₀
    apply (le_div_iff₀ hC').mpr
    dsimp [B]
    linarith
  exact harmonic_nonsummable (summable_of_sum_range_le (fun i => (harmonic_pos i).le) H)

/-- Exact optimum of the Hardy constant on the geometric-inner boundary q=0. -/
theorem sharp_hardy_constant_zero {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) (hsk : s < k) :
    IsLeast {C : ℝ | IsHardyBound k s 0 C} ((1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹)) := by
  refine ⟨?_,?_⟩
  · intro x hx hS
    exact pasteczka_remaining_cases_unconditional hk hs hsk le_rfl x hx hS
  · intro C hC
    exact sharp_zero_lower (by omega) (by linarith) hsk hC

/-- The strict formulation of Hardy property used in the original 2015 paper.
The sharper non-strict bound and its q=0 optimum are proved above. -/
theorem pasteczka_original_hardy_property {k : ℕ} (hk : 2 ≤ k) {s q : ℝ}
    (hs : 1 < s) (hsk : s < k) (hq : q ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ → ℝ, (∀ i, 0 < x i) → Summable x →
      Summable (prefixMixedMean k s q x) ∧
      (∑' n, prefixMixedMean k s q x n) < C*(∑' n, x n) := by
  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hp1 : s/(k:ℝ)<1 := (div_lt_iff₀ hkR).mpr (by simpa using hsk)
  have hK : 0 < (1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨(1-s/(k:ℝ))^(-(s/(k:ℝ))⁻¹)+1, by linarith,?_⟩
  intro x hx hS
  obtain ⟨hM,hB⟩ := pasteczka_remaining_cases_unconditional hk hs hsk hq x hx hS
  have hpos : 0 < ∑' n, x n := by
    have H := hS.sum_le_tsum {0} (fun i _ => (hx i).le)
    simp at H
    exact (hx 0).trans_le H
  exact ⟨hM,hB.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)⟩

end PasteczkaHardy
