module

public import problems.pasteczka_mixed_hardy.lean.MixedMeans

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Finset

namespace PasteczkaHardy

/-- The unnormalized elementary symmetric function. -/
noncomputable def elem (T : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ U ∈ T.powersetCard k, ∏ i ∈ U, y i

theorem elem_nonneg {T : Finset ℕ} (k : ℕ) {y : ℕ → ℝ} (hy : ∀ i ∈ T, 0 ≤ y i) :
    0 ≤ elem T k y := by
  exact sum_nonneg fun U hU => prod_nonneg fun i hi => hy i ((mem_powersetCard.mp hU).1 hi)

theorem elem_zero (T : Finset ℕ) (y : ℕ → ℝ) : elem T 0 y = 1 := by
  simp [elem,powersetCard_zero]

theorem elem_insert {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) (k : ℕ) (y : ℕ → ℝ) :
    elem (insert a T) (k+1) y = elem T (k+1) y + y a * elem T k y := by
  classical
  unfold elem
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · apply congrArg (fun z => _ + z)
    apply sum_congr rfl
    intro U hU
    exact prod_insert (fun h => ha ((mem_powersetCard.mp hU).1 h))
  · intro U hU V hV hEq
    have hu : a ∉ U := fun h => ha ((mem_powersetCard.mp hU).1 h)
    have hv : a ∉ V := fun h => ha ((mem_powersetCard.mp hV).1 h)
    simpa [erase_insert hu,erase_insert hv] using congrArg (fun W => W.erase a) hEq
  · apply disjoint_left.mpr
    intro U hU hU'
    obtain ⟨V,_,rfl⟩ := mem_image.mp hU'
    exact ha ((mem_powersetCard.mp hU).1 (mem_insert_self ..))

/-- Removing the larger input cannot increase the elementary symmetric function. -/
theorem elem_erase_antitone {T : Finset ℕ} {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T)
    (k : ℕ) {y : ℕ → ℝ} (hy : ∀ a ∈ T, 0 ≤ y a) (hij : y i ≤ y j) :
    elem (T.erase j) k y ≤ elem (T.erase i) k y := by
  classical
  by_cases he : i=j
  · simp [he]
  cases k with
  | zero => simp [elem_zero]
  | succ k =>
      let S := (T.erase i).erase j
      have hSi : i ∉ S := by simp [S]
      have hSj : j ∉ S := by simp [S]
      have h1 : insert i S = T.erase j := by
        rw [show S = (T.erase j).erase i by simp [S,erase_right_comm]]
        exact insert_erase (mem_erase.mpr ⟨he,hi⟩)
      have h2 : insert j S = T.erase i := insert_erase (mem_erase.mpr ⟨Ne.symm he,hj⟩)
      rw [← h1,← h2,elem_insert hSi,elem_insert hSj]
      have helem : 0 ≤ elem S k y := elem_nonneg k (fun a ha => hy a (mem_of_mem_erase (mem_of_mem_erase ha)))
      linarith [mul_le_mul_of_nonneg_right hij helem]

/-- Double counting marked (k+1)-subsets. -/
theorem elem_marked (T : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) :
    (k+1:ℝ) * elem T (k+1) y = ∑ i ∈ T, y i * elem (T.erase i) k y := by
  classical
  have hL : (k+1:ℝ) * elem T (k+1) y =
      ∑ U ∈ T.powersetCard (k+1), ∑ _i ∈ U, ∏ j ∈ U, y j := by
    rw [elem,mul_sum]
    apply sum_congr rfl
    intro U hU
    simp [(mem_powersetCard.mp hU).2,nsmul_eq_mul]
  rw [hL]
  simp only [elem,mul_sum,sum_sigma']
  refine sum_bij (fun p _ => ⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨U,i⟩ hp
    obtain ⟨hU,hi⟩ := mem_sigma.mp hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    apply mem_sigma.mpr
    refine ⟨hsub hi,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro a ha
      exact mem_erase.mpr ⟨(mem_erase.mp ha).1,hsub (mem_erase.mp ha).2⟩
    · rw [card_erase_of_mem hi,hcard]
      omega
  · rintro ⟨U,i⟩ hU ⟨V,j⟩ hV he
    obtain ⟨_,hi⟩ := mem_sigma.mp hU
    obtain ⟨_,hj⟩ := mem_sigma.mp hV
    have hij := congrArg Sigma.fst he
    change i=j at hij
    subst j
    have hUV : U.erase i = V.erase i := by
      simpa using he
    change i ∈ U at hi
    change i ∈ V at hj
    have he' : U=V := by rw [← insert_erase hi,← insert_erase hj,hUV]
    subst V
    rfl
  · rintro ⟨i,U⟩ hp
    obtain ⟨hi,hU⟩ := mem_sigma.mp hp
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    have hn : i ∉ U := fun h => notMem_erase i T (hsub h)
    refine ⟨⟨insert i U,i⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_insert_of_notMem hn,hcard]⟩,mem_insert_self ..⟩,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hi
      · exact mem_of_mem_erase (hsub ha)
    · simp [erase_insert hn]
  · rintro ⟨U,i⟩ hU
    obtain ⟨_,hi⟩ := mem_sigma.mp hU
    change (∏ j ∈ U, y j) = y i * ∏ j ∈ U.erase i, y j
    rw [← prod_erase_mul U y hi,mul_comm]

/-- Double counting a k-subset together with a deleted element outside it. -/
theorem elem_sum_erase (T : Finset ℕ) (k : ℕ) (y : ℕ → ℝ) :
    ∑ i ∈ T, elem (T.erase i) k y = (T.card-k:ℕ) * elem T k y := by
  classical
  have hR : (T.card-k:ℕ) * elem T k y =
      ∑ U ∈ T.powersetCard k, ∑ _i ∈ T\U, ∏ j ∈ U, y j := by
    rw [elem,mul_sum]
    apply sum_congr rfl
    intro U hU
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
    simp [card_sdiff_of_subset hsub,hcard,nsmul_eq_mul]
  rw [hR]
  simp only [elem,sum_sigma']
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
  · simp

/-- Reversed Chebyshev inequality for two oppositely ordered finite arrays. -/
theorem reversed_chebyshev (T : Finset ℕ) (a b : ℕ → ℝ)
    (h : ∀ i ∈ T, ∀ j ∈ T, (a i-a j)*(b i-b j) ≤ 0) :
    (T.card:ℝ) * (∑ i ∈ T, a i*b i) ≤ (∑ i ∈ T, a i) * (∑ i ∈ T, b i) := by
  have hsum : (∑ i ∈ T, ∑ j ∈ T, (a i-a j)*(b i-b j)) ≤ 0 :=
    sum_nonpos fun i hi => sum_nonpos fun j hj => h i hi j hj
  have he : (∑ i ∈ T, ∑ j ∈ T, (a i-a j)*(b i-b j)) =
      2*((T.card:ℝ) * (∑ i ∈ T, a i*b i) - (∑ i ∈ T, a i) * (∑ i ∈ T, b i)) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
    rw [← mul_sum]
    ring
  rw [he] at hsum
  linarith

/-- One step in the normalized elementary-symmetric-mean inequality. -/
theorem elem_step (T : Finset ℕ) (k : ℕ) {y : ℕ → ℝ} (hy : ∀ i ∈ T, 0 ≤ y i) :
    (T.card:ℝ) * (k+1:ℝ) * elem T (k+1) y ≤
      (∑ i ∈ T, y i) * ((T.card-k:ℕ):ℝ) * elem T k y := by
  have h := reversed_chebyshev T y (fun i => elem (T.erase i) k y) (by
    intro i hi j hj
    rcases le_total (y i) (y j) with he|he
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
        (sub_nonneg.mpr (elem_erase_antitone hi hj k hy he))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he)
        (sub_nonpos.mpr (elem_erase_antitone hj hi k hy he)))
  rw [← elem_marked,elem_sum_erase] at h
  simpa only [mul_assoc] using h

/-- Maclaurin's upper bound for elementary symmetric means, derived directly
from reversed Chebyshev and double-counting. -/
theorem maclaurin_proved : Maclaurin := by
  intro T k hk hkn y hy
  have hT : 0 < T.card := by omega
  have hTR : 0 < (T.card:ℝ) := by exact_mod_cast hT
  have H (k : ℕ) (hk : k ≤ T.card) : elem T k y ≤ (T.card.choose k:ℝ) * (avg T y)^k := by
    induction k with
    | zero => simp [elem_zero]
    | succ k ih =>
        have hK : k ≤ T.card := by omega
        have hs := elem_step T k hy
        have ha : 0 ≤ ∑ i ∈ T, y i := sum_nonneg hy
        have hb : 0 ≤ ((T.card-k:ℕ):ℝ) := by positivity
        have hd := mul_le_mul_of_nonneg_left (ih hK) (mul_nonneg ha hb)
        have hm := hs.trans hd
        have he : (T.card.choose (k+1):ℝ)*(k+1:ℝ) =
            (T.card.choose k:ℝ)*((T.card-k:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq T.card k
        have havg : ∑ i ∈ T, y i = (T.card:ℝ) * avg T y := by
          unfold avg
          field_simp [hTR.ne']
        apply le_of_mul_le_mul_left _ (mul_pos hTR (by positivity : 0 < (k+1:ℝ)))
        calc
          (T.card:ℝ)*(k+1:ℝ)*elem T (k+1) y ≤
            (∑ i ∈ T, y i) * ((T.card-k:ℕ):ℝ) * ((T.card.choose k:ℝ)*(avg T y)^k) := hm
          _ = (T.card:ℝ)*(k+1:ℝ) * ((T.card.choose (k+1):ℝ) * (avg T y)^(k+1)) := by
            rw [havg,pow_succ]
            linear_combination -(T.card:ℝ) * (avg T y)^(k+1) * he
  have hc : 0 < (T.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  unfold avg
  rw [card_powersetCard]
  apply (div_le_iff₀ hc).mpr
  simpa [elem,avg,mul_comm] using H k hkn

end PasteczkaHardy
