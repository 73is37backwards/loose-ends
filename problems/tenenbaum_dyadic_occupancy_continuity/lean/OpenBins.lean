module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Convention
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.DivisorGrowth
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.LawTransfer

@[expose] public section
open Finset Filter
open scoped BigOperators Topology
namespace Occupancy
noncomputable section
/-- Both endpoints of the original 1981 bins are excluded. -/
def openBins (n:ℕ) : Finset ℤ :=
  (n.divisors.filter (fun d:ℕ => ((⌊Real.logb 2 (d:ℝ)⌋:ℤ):ℝ)<Real.logb 2 (d:ℝ))).image
    (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)⌋)
theorem openBins_mem (n:ℕ) (i:ℤ) :
    i∈openBins n ↔ ∃ d∈n.divisors, (2:ℝ)^i < (d:ℝ) ∧ (d:ℝ)<(2:ℝ)^(i+1) := by
  constructor
  · intro hi
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hi
    obtain ⟨hd,hlo⟩ := Finset.mem_filter.mp hd
    have hhi := Int.lt_floor_add_one (Real.logb 2 (d:ℝ))
    have hpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    refine ⟨d,hd,?_,?_⟩
    · rw [← Real.rpow_intCast]
      exact (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) hpos).mp (by rwa [← he])
    · rw [← Real.rpow_intCast]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hpos).mp (by push_cast; rwa [← he])
  · rintro ⟨d,hd,hlo,hhi⟩
    have hpos : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [← Real.rpow_intCast] at hlo hhi
    have hlo := (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<2) hpos).mpr hlo
    have hhi := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) hpos).mpr hhi
    have H : ⌊Real.logb 2 (d:ℝ)⌋=i := Int.floor_eq_iff.mpr ⟨hlo.le,by push_cast at hhi; exact hhi⟩
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,by rwa [H]⟩,H⟩
theorem openBins_subset_floor (n:ℕ) : openBins n⊆floorBins n := by
  intro i hi
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨d,(Finset.mem_filter.mp hd).1,he⟩
theorem floor_open_sdiff_subset (n:ℕ) :
    floorBins n \ openBins n ⊆
      (Finset.range (n.factorization 2+1)).image (fun k:ℕ => (k:ℤ)) := by
  intro i hi
  obtain ⟨hfloor,hnopen⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hfloor
  have H : Real.logb 2 (d:ℝ)=(i:ℝ) := by
    have hl := Int.floor_le (Real.logb 2 (d:ℝ))
    rw [he] at hl
    apply le_antisymm _ hl
    by_contra! h
    exact hnopen (Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,by rwa [he]⟩,he⟩)
  obtain ⟨hi0,hd2⟩ := log_integer_power_two d (Nat.pos_of_mem_divisors hd) i H
  have hn := (Nat.mem_divisors.mp hd).2
  have hdiv := (Nat.mem_divisors.mp hd).1
  rw [hd2] at hdiv
  have hk : i.toNat≤n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hdiv
  exact Finset.mem_image.mpr ⟨i.toNat,Finset.mem_range.mpr (by omega),Int.toNat_of_nonneg hi0⟩
theorem strict_bin_count_error (n:ℕ) :
    |((floorBins n).card:ℝ)-(openBins n).card|≤(n.factorization 2:ℝ)+1 := by
  have hsub := openBins_subset_floor n
  have hle := Finset.card_le_card hsub
  have hbound := Finset.card_le_card (floor_open_sdiff_subset n)
  have hinj : Function.Injective (fun k:ℕ => (k:ℤ)) := fun a b h=>by change (a:ℤ)=(b:ℤ) at h; exact_mod_cast h
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hinj, Finset.card_range] at hbound
  have hleR : ((openBins n).card:ℝ)≤(floorBins n).card := by exact_mod_cast hle
  rw [abs_of_nonneg (sub_nonneg.mpr hleR),← Nat.cast_sub hle,← Nat.cast_one,← Nat.cast_add]
  exact_mod_cast hbound
def openError (n:ℕ) : ℝ :=
  |((phaseBins (divisorCenters n) 0).card:ℝ)/(n.divisors.card:ℝ) -
    ((openBins n).card:ℝ)/(n.divisors.card:ℝ)|
theorem openError_nonneg (n:ℕ) : 0≤openError n := abs_nonneg _
theorem openError_le_v2 (n:ℕ) :
    openError n ≤ ((n.factorization 2:ℝ)+1)*reciprocalTau n := by
  unfold openError reciprocalTau
  rw [← floorBins_card_phase_zero,← sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(n.divisors.card:ℝ))]
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (strict_bin_count_error n) (by positivity)
theorem openError_le_one (n:ℕ) : openError n≤1 := by
  unfold openError
  rw [← floorBins_card_phase_zero,← sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(n.divisors.card:ℝ))]
  have hle := Finset.card_le_card (openBins_subset_floor n)
  have hbound : (floorBins n).card≤n.divisors.card := Finset.card_image_le
  have hleR : ((openBins n).card:ℝ)≤(floorBins n).card := by exact_mod_cast hle
  have hh : 0≤((floorBins n).card:ℝ)-(openBins n).card := sub_nonneg.mpr hleR
  rw [abs_of_nonneg hh]
  by_cases hn : n.divisors.card=0
  · simp [hn]
  · apply (div_le_one (by positivity)).mpr
    have H : ((floorBins n).card:ℝ)≤n.divisors.card := by exact_mod_cast hbound
    linarith [Nat.cast_nonneg (α:=ℝ) (openBins n).card]
theorem openError_split (K n:ℕ) (hn:0 < n) :
    openError n≤(K:ℝ)*reciprocalTau n+(if 2^K∣n then 1 else 0) := by
  by_cases h : n.factorization 2<K
  · apply (openError_le_v2 n).trans
    have H : (n.factorization 2:ℝ)+1≤(K:ℝ) := by exact_mod_cast (show n.factorization 2+1≤K by omega)
    have hm := mul_le_mul_of_nonneg_right H (reciprocalTau_nonneg n)
    exact hm.trans (le_add_of_nonneg_right (by split <;> norm_num))
  · have hd : 2^K∣n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
    simp only [hd,ite_true]
    exact (openError_le_one n).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (reciprocalTau_nonneg n)))
theorem mean_multiples_le (N q:ℕ) (hN:0 < N) (hq:0 < q) :
    (∑ n∈Icc 1 N,(if q∣n then (1:ℝ) else 0))/(N:ℝ) ≤ 1/(q:ℝ) := by
  have hset : ((Icc 1 N).filter (fun n=>q∣n)) = ((range (N+1)).filter (fun n=>n≠0 ∧ q∣n)) := by
    ext n
    simp
    omega
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hset,Nat.card_multiples']
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ (by exact_mod_cast hq)).mpr
  exact_mod_cast Nat.div_mul_le_self N q
theorem openError_average_bound (K N:ℕ) (hN:0 < N) :
    (∑ n∈Icc 1 N,openError n)/(N:ℝ) ≤
      (K:ℝ)*((∑ n∈Icc 1 N,reciprocalTau n)/(N:ℝ))+1/((2^K:ℕ):ℝ) := by
  have H : (∑ n∈Icc 1 N,openError n) ≤ ∑ n∈Icc 1 N,
      ((K:ℝ)*reciprocalTau n+(if 2^K∣n then 1 else 0)) :=
    Finset.sum_le_sum (fun n hn=>openError_split K n (by have := (Finset.mem_Icc.mp hn).1;omega))
  apply (div_le_div_of_nonneg_right H (by positivity)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc]
  exact add_le_add (le_refl _) (mean_multiples_le N (2^K) hN (by positivity))
theorem openError_mean_zero :
    Tendsto (fun N:ℕ => (∑ n∈Icc 1 N,openError n)/(N:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (2/ε))
  have hK0 : 0<(K:ℝ) := by linarith [le_max_left (1:ℝ) (2/ε)]
  have hpow : (K:ℝ)<((2^K:ℕ):ℝ) := by exact_mod_cast K.lt_two_pow_self
  have hsmall : 1/((2^K:ℕ):ℝ)<ε/2 := by
    have H := (le_max_right (1:ℝ) (2/ε)).trans_lt (hK.trans hpow)
    have H' := (div_lt_iff₀ hε).mp H
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (reciprocalTau_mean_zero_unconditional.eventually (gt_mem_nhds (show (0:ℝ)<ε/(2*(K:ℝ)) by positivity)))
  refine ⟨max N₀ 1,?_⟩
  intro N hN
  have hpos : 0 < N := by omega
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun n _=>openError_nonneg n) (by positivity))]
  apply lt_of_le_of_lt (openError_average_bound K N hpos)
  have hmean := hN₀ N ((le_max_left _ _).trans hN)
  have H := (lt_div_iff₀ (show 0<2*(K:ℝ) by positivity)).mp hmean
  linarith


theorem openBins_nonneg (n:ℕ) (i:ℤ) (hi:i∈openBins n) : 0 ≤ i := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have hp := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  apply Int.floor_nonneg.mpr
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)

def openDyadicRatio (n:ℕ) : ℝ := ((openBins n).card:ℝ)/(n.divisors.card:ℝ)
theorem open_lipschitz_average_diff (f:ℝ→ℝ) (L:ℝ) (_hL:0≤L)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) :
    Tendsto (fun N=>naturalAverage (f∘upperDyadicRatio) N-
      naturalAverage (f∘openDyadicRatio) N) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) ?_
    (by simpa only [mul_zero] using (tendsto_const_nhds (x:=L)).mul openError_mean_zero)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  unfold naturalAverage
  rw [←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos (show (0:ℝ)<N by exact_mod_cast hN)]
  rw [←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  exact hLip (upperDyadicRatio n) (openDyadicRatio n)
theorem open_law_from_upper (f:ℝ→ℝ) (L:ℝ) (hL:0≤L)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) (z:ℝ)
    (h:Tendsto (naturalAverage (f∘upperDyadicRatio)) atTop (𝓝 z)) :
    Tendsto (naturalAverage (f∘openDyadicRatio)) atTop (𝓝 z) := by
  have H:=h.sub (open_lipschitz_average_diff f L hL hLip)
  simpa only [sub_sub_cancel,sub_zero] using H

end
end Occupancy

