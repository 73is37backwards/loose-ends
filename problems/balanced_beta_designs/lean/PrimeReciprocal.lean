module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic

@[expose] public section

namespace BalancedBeta

open Finset

/-- Small divisors used for an overestimate certificate. A prime always survives this wheel;
the proof does not need the wheel to reject all composites. -/
private def wheel : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

private def wheelOK (p : ℕ) : Bool := wheel.all (fun q => p == q || !(p % q == 0))

private theorem prime_passes_wheel {p : ℕ} (hp : p.Prime) : wheelOK p = true := by
  unfold wheelOK
  apply List.all_eq_true.mpr
  intro q hq
  have hq2 : 2 ≤ q := by simp [wheel] at hq; omega
  by_cases he : q=p
  · simp [he]
  · have hn : ¬q ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with hh | hh
      · omega
      · exact he hh
    have hm : p % q ≠ 0 := fun hh => hn (Nat.dvd_iff_mod_eq_zero.mpr hh)
    simp [hm,Ne.symm he]

/-- Rounded-up reciprocals with denominator 10^8 over a finite superset of the odd primes. -/
private def roundedWheel (p : ℕ) : ℕ :=
  if 3 ≤ p ∧ wheelOK p = true then (100000000+p-1)/p else 0

private theorem roundedWheel_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (1 : ℝ)/p ≤ (roundedWheel p : ℝ)/100000000 := by
  have hn := Nat.mod_add_div (100000000+p-1) p
  have hm := Nat.mod_lt (100000000+p-1) hp.pos
  have hsum : 100000000 ≤ p*((100000000+p-1)/p) := by omega
  have hq : (100000000 : ℝ) ≤ (p : ℝ)*(( (100000000+p-1)/p : ℕ) : ℝ) := by exact_mod_cast hsum
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  unfold roundedWheel
  rw [ite_eq_left ⟨hp3,prime_passes_wheel hp⟩]
  apply (div_le_div_iff₀ hpR (by norm_num : (0 : ℝ) < 100000000)).mpr
  simpa [mul_comm] using hq

private def blockNumerator (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => blockNumerator a n + roundedWheel (a+n)

private theorem blockNumerator_sum (a n : ℕ) :
    blockNumerator a n = ∑ i ∈ range n, roundedWheel (a+i) := by
  induction n with
  | zero => simp [blockNumerator]
  | succ n ih => rw [blockNumerator, sum_range_succ, ih]

private theorem blockNumerator_add (a m n : ℕ) :
    blockNumerator a (m+n) = blockNumerator a m + blockNumerator (a+m) n := by
  induction n with
  | zero => simp [blockNumerator]
  | succ n ih =>
    change blockNumerator a (m+n)+roundedWheel (a+(m+n)) =
      blockNumerator a m+(blockNumerator (a+m) n+roundedWheel ((a+m)+n))
    rw [ih]
    simp [Nat.add_assoc]

private theorem primeReciprocal_bound (N : ℕ) :
    ∑ p ∈ (Icc 3 N).filter Nat.Prime, (1 : ℝ)/p ≤ (blockNumerator 0 (N+1) : ℝ)/100000000 := by
  calc
    _ ≤ ∑ p ∈ (Icc 3 N).filter Nat.Prime, (roundedWheel p : ℝ)/100000000 := by
      apply sum_le_sum
      intro p hp
      simp only [mem_filter,mem_Icc] at hp
      exact roundedWheel_bound hp.2 hp.1.1
    _ ≤ ∑ p ∈ range (N+1), (roundedWheel p : ℝ)/100000000 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [mem_filter,mem_Icc] at hp
        exact mem_range.mpr (by omega)
      · intro p _ _
        positivity
    _ = _ := by
      rw [← sum_div, blockNumerator_sum]
      simp

private theorem combine_prefix (a n b A B T : ℕ)
    (hab : a+n=b) (ha : blockNumerator 0 a = A) (hn : blockNumerator a n = B)
    (hT : A+B=T) : blockNumerator 0 b = T := by
  rw [← hab,blockNumerator_add,Nat.zero_add,ha,hn,hT]

/-! The integer certificate uses independent bounded chunks, each kernel-checked by `decide`. -/

set_option maxRecDepth 12000 in
private theorem block_0_512 : blockNumerator 0 512 = 160066271 := by decide
private theorem prefix_512 : blockNumerator 0 512 = 160066271 := block_0_512

set_option maxRecDepth 12000 in
private theorem block_512_1024 : blockNumerator 512 512 = 10135726 := by decide
private theorem prefix_1024 : blockNumerator 0 1024 = 170201997 :=
  combine_prefix 512 512 1024 160066271 10135726 170201997 (by decide) prefix_512 block_512_1024 (by decide)

set_option maxRecDepth 12000 in
private theorem block_1024_1536 : blockNumerator 1024 512 = 5558105 := by decide
private theorem prefix_1536 : blockNumerator 0 1536 = 175760102 :=
  combine_prefix 1024 512 1536 170201997 5558105 175760102 (by decide) prefix_1024 block_1024_1536 (by decide)

set_option maxRecDepth 12000 in
private theorem block_1536_2048 : blockNumerator 1536 512 = 3781794 := by decide
private theorem prefix_2048 : blockNumerator 0 2048 = 179541896 :=
  combine_prefix 1536 512 2048 175760102 3781794 179541896 (by decide) prefix_1536 block_1536_2048 (by decide)

set_option maxRecDepth 12000 in
private theorem block_2048_2560 : blockNumerator 2048 512 = 2878989 := by decide
private theorem prefix_2560 : blockNumerator 0 2560 = 182420885 :=
  combine_prefix 2048 512 2560 179541896 2878989 182420885 (by decide) prefix_2048 block_2048_2560 (by decide)

set_option maxRecDepth 12000 in
private theorem block_2560_3072 : blockNumerator 2560 512 = 2280896 := by decide
private theorem prefix_3072 : blockNumerator 0 3072 = 184701781 :=
  combine_prefix 2560 512 3072 182420885 2280896 184701781 (by decide) prefix_2560 block_2560_3072 (by decide)

set_option maxRecDepth 12000 in
private theorem block_3072_3584 : blockNumerator 3072 512 = 1887255 := by decide
private theorem prefix_3584 : blockNumerator 0 3584 = 186589036 :=
  combine_prefix 3072 512 3584 184701781 1887255 186589036 (by decide) prefix_3072 block_3072_3584 (by decide)

set_option maxRecDepth 12000 in
private theorem block_3584_4096 : blockNumerator 3584 512 = 1615958 := by decide
private theorem prefix_4096 : blockNumerator 0 4096 = 188204994 :=
  combine_prefix 3584 512 4096 186589036 1615958 188204994 (by decide) prefix_3584 block_3584_4096 (by decide)

set_option maxRecDepth 12000 in
private theorem block_4096_4608 : blockNumerator 4096 512 = 1357450 := by decide
private theorem prefix_4608 : blockNumerator 0 4608 = 189562444 :=
  combine_prefix 4096 512 4608 188204994 1357450 189562444 (by decide) prefix_4096 block_4096_4608 (by decide)

set_option maxRecDepth 12000 in
private theorem block_4608_5046 : blockNumerator 4608 438 = 1076338 := by decide
private theorem prefix_5046 : blockNumerator 0 5046 = 190638782 :=
  combine_prefix 4608 438 5046 189562444 1076338 190638782 (by decide) prefix_4608 block_4608_5046 (by decide)

set_option maxRecDepth 12000 in
private theorem block_5046_5558 : blockNumerator 5046 512 = 1092803 := by decide
private theorem prefix_5558 : blockNumerator 0 5558 = 191731585 :=
  combine_prefix 5046 512 5558 190638782 1092803 191731585 (by decide) prefix_5046 block_5046_5558 (by decide)

set_option maxRecDepth 12000 in
private theorem block_5558_6001 : blockNumerator 5558 443 = 867207 := by decide
private theorem prefix_6001 : blockNumerator 0 6001 = 192598792 :=
  combine_prefix 5558 443 6001 191731585 867207 192598792 (by decide) prefix_5558 block_5558_6001 (by decide)

set_option maxRecDepth 12000 in
private theorem block_6001_6513 : blockNumerator 6001 512 = 945380 := by decide
private theorem prefix_6513 : blockNumerator 0 6513 = 193544172 :=
  combine_prefix 6001 512 6513 192598792 945380 193544172 (by decide) prefix_6001 block_6001_6513 (by decide)

set_option maxRecDepth 12000 in
private theorem block_6513_7025 : blockNumerator 6513 512 = 915157 := by decide
private theorem prefix_7025 : blockNumerator 0 7025 = 194459329 :=
  combine_prefix 6513 512 7025 193544172 915157 194459329 (by decide) prefix_6513 block_6513_7025 (by decide)

set_option maxRecDepth 12000 in
private theorem block_7025_7537 : blockNumerator 7025 512 = 713794 := by decide
private theorem prefix_7537 : blockNumerator 0 7537 = 195173123 :=
  combine_prefix 7025 512 7537 194459329 713794 195173123 (by decide) prefix_7025 block_7025_7537 (by decide)

set_option maxRecDepth 12000 in
private theorem block_7537_8049 : blockNumerator 7537 512 = 747110 := by decide
private theorem prefix_8049 : blockNumerator 0 8049 = 195920233 :=
  combine_prefix 7537 512 8049 195173123 747110 195920233 (by decide) prefix_7537 block_7537_8049 (by decide)

set_option maxRecDepth 12000 in
private theorem block_8049_8561 : blockNumerator 8049 512 = 699716 := by decide
private theorem prefix_8561 : blockNumerator 0 8561 = 196619949 :=
  combine_prefix 8049 512 8561 195920233 699716 196619949 (by decide) prefix_8049 block_8049_8561 (by decide)

set_option maxRecDepth 12000 in
private theorem block_8561_9073 : blockNumerator 8561 512 = 737517 := by decide
private theorem prefix_9073 : blockNumerator 0 9073 = 197357466 :=
  combine_prefix 8561 512 9073 196619949 737517 197357466 (by decide) prefix_8561 block_8561_9073 (by decide)

set_option maxRecDepth 12000 in
private theorem block_9073_9585 : blockNumerator 9073 512 = 643130 := by decide
private theorem prefix_9585 : blockNumerator 0 9585 = 198000596 :=
  combine_prefix 9073 512 9585 197357466 643130 198000596 (by decide) prefix_9073 block_9073_9585 (by decide)

set_option maxRecDepth 12000 in
private theorem block_9585_10097 : blockNumerator 9585 512 = 610383 := by decide
private theorem prefix_10097 : blockNumerator 0 10097 = 198610979 :=
  combine_prefix 9585 512 10097 198000596 610383 198610979 (by decide) prefix_9585 block_9585_10097 (by decide)

set_option maxRecDepth 12000 in
private theorem block_10097_10609 : blockNumerator 10097 512 = 580017 := by decide
private theorem prefix_10609 : blockNumerator 0 10609 = 199190996 :=
  combine_prefix 10097 512 10609 198610979 580017 199190996 (by decide) prefix_10097 block_10097_10609 (by decide)

set_option maxRecDepth 12000 in
private theorem block_10609_11121 : blockNumerator 10609 512 = 552175 := by decide
private theorem prefix_11121 : blockNumerator 0 11121 = 199743171 :=
  combine_prefix 10609 512 11121 199190996 552175 199743171 (by decide) prefix_10609 block_10609_11121 (by decide)

set_option maxRecDepth 12000 in
private theorem block_11121_11633 : blockNumerator 11121 512 = 492371 := by decide
private theorem prefix_11633 : blockNumerator 0 11633 = 200235542 :=
  combine_prefix 11121 512 11633 199743171 492371 200235542 (by decide) prefix_11121 block_11121_11633 (by decide)

set_option maxRecDepth 12000 in
private theorem block_11633_12145 : blockNumerator 11633 512 = 504867 := by decide
private theorem prefix_12145 : blockNumerator 0 12145 = 200740409 :=
  combine_prefix 11633 512 12145 200235542 504867 200740409 (by decide) prefix_11633 block_11633_12145 (by decide)

set_option maxRecDepth 12000 in
private theorem block_12145_12657 : blockNumerator 12145 512 = 523962 := by decide
private theorem prefix_12657 : blockNumerator 0 12657 = 201264371 :=
  combine_prefix 12145 512 12657 200740409 523962 201264371 (by decide) prefix_12145 block_12145_12657 (by decide)

set_option maxRecDepth 12000 in
private theorem block_12657_13169 : blockNumerator 12657 512 = 456824 := by decide
private theorem prefix_13169 : blockNumerator 0 13169 = 201721195 :=
  combine_prefix 12657 512 13169 201264371 456824 201721195 (by decide) prefix_12657 block_12657_13169 (by decide)

set_option maxRecDepth 12000 in
private theorem block_13169_13681 : blockNumerator 13169 512 = 424929 := by decide
private theorem prefix_13681 : blockNumerator 0 13681 = 202146124 :=
  combine_prefix 13169 512 13681 201721195 424929 202146124 (by decide) prefix_13169 block_13169_13681 (by decide)

set_option maxRecDepth 12000 in
private theorem block_13681_14193 : blockNumerator 13681 512 = 438512 := by decide
private theorem prefix_14193 : blockNumerator 0 14193 = 202584636 :=
  combine_prefix 13681 512 14193 202146124 438512 202584636 (by decide) prefix_13681 block_13681_14193 (by decide)

set_option maxRecDepth 12000 in
private theorem block_14193_14705 : blockNumerator 14193 512 = 408163 := by decide
private theorem prefix_14705 : blockNumerator 0 14705 = 202992799 :=
  combine_prefix 14193 512 14705 202584636 408163 202992799 (by decide) prefix_14193 block_14193_14705 (by decide)

set_option maxRecDepth 12000 in
private theorem block_14705_15217 : blockNumerator 14705 512 = 421750 := by decide
private theorem prefix_15217 : blockNumerator 0 15217 = 203414549 :=
  combine_prefix 14705 512 15217 202992799 421750 203414549 (by decide) prefix_14705 block_14705_15217 (by decide)

set_option maxRecDepth 12000 in
private theorem block_15217_15729 : blockNumerator 15217 512 = 414311 := by decide
private theorem prefix_15729 : blockNumerator 0 15729 = 203828860 :=
  combine_prefix 15217 512 15729 203414549 414311 203828860 (by decide) prefix_15217 block_15217_15729 (by decide)

set_option maxRecDepth 12000 in
private theorem block_15729_16241 : blockNumerator 15729 512 = 413134 := by decide
private theorem prefix_16241 : blockNumerator 0 16241 = 204241994 :=
  combine_prefix 15729 512 16241 203828860 413134 204241994 (by decide) prefix_15729 block_15729_16241 (by decide)

set_option maxRecDepth 12000 in
private theorem block_16241_16753 : blockNumerator 16241 512 = 333404 := by decide
private theorem prefix_16753 : blockNumerator 0 16753 = 204575398 :=
  combine_prefix 16241 512 16753 204241994 333404 204575398 (by decide) prefix_16241 block_16241_16753 (by decide)

set_option maxRecDepth 12000 in
private theorem block_16753_17265 : blockNumerator 16753 512 = 358752 := by decide
private theorem prefix_17265 : blockNumerator 0 17265 = 204934150 :=
  combine_prefix 16753 512 17265 204575398 358752 204934150 (by decide) prefix_16753 block_16753_17265 (by decide)

set_option maxRecDepth 12000 in
private theorem block_17265_17777 : blockNumerator 17265 512 = 365370 := by decide
private theorem prefix_17777 : blockNumerator 0 17777 = 205299520 :=
  combine_prefix 17265 512 17777 204934150 365370 205299520 (by decide) prefix_17265 block_17265_17777 (by decide)

set_option maxRecDepth 12000 in
private theorem block_17777_18289 : blockNumerator 17777 512 = 349286 := by decide
private theorem prefix_18289 : blockNumerator 0 18289 = 205648806 :=
  combine_prefix 17777 512 18289 205299520 349286 205648806 (by decide) prefix_17777 block_17777_18289 (by decide)

set_option maxRecDepth 12000 in
private theorem block_18289_18801 : blockNumerator 18289 512 = 318253 := by decide
private theorem prefix_18801 : blockNumerator 0 18801 = 205967059 :=
  combine_prefix 18289 512 18801 205648806 318253 205967059 (by decide) prefix_18289 block_18289_18801 (by decide)

set_option maxRecDepth 12000 in
private theorem block_18801_19313 : blockNumerator 18801 512 = 288349 := by decide
private theorem prefix_19313 : blockNumerator 0 19313 = 206255408 :=
  combine_prefix 18801 512 19313 205967059 288349 206255408 (by decide) prefix_18801 block_18801_19313 (by decide)

set_option maxRecDepth 12000 in
private theorem block_19313_19825 : blockNumerator 19313 512 = 327309 := by decide
private theorem prefix_19825 : blockNumerator 0 19825 = 206582717 :=
  combine_prefix 19313 512 19825 206255408 327309 206582717 (by decide) prefix_19313 block_19313_19825 (by decide)

set_option maxRecDepth 12000 in
private theorem block_19825_20337 : blockNumerator 19825 512 = 313994 := by decide
private theorem prefix_20337 : blockNumerator 0 20337 = 206896711 :=
  combine_prefix 19825 512 20337 206582717 313994 206896711 (by decide) prefix_19825 block_19825_20337 (by decide)

set_option maxRecDepth 12000 in
private theorem block_20337_20849 : blockNumerator 20337 512 = 301343 := by decide
private theorem prefix_20849 : blockNumerator 0 20849 = 207198054 :=
  combine_prefix 20337 512 20849 206896711 301343 207198054 (by decide) prefix_20337 block_20337_20849 (by decide)

set_option maxRecDepth 12000 in
private theorem block_20849_21361 : blockNumerator 20849 512 = 293786 := by decide
private theorem prefix_21361 : blockNumerator 0 21361 = 207491840 :=
  combine_prefix 20849 512 21361 207198054 293786 207491840 (by decide) prefix_20849 block_20849_21361 (by decide)

set_option maxRecDepth 12000 in
private theorem block_21361_21873 : blockNumerator 21361 512 = 309890 := by decide
private theorem prefix_21873 : blockNumerator 0 21873 = 207801730 :=
  combine_prefix 21361 512 21873 207491840 309890 207801730 (by decide) prefix_21361 block_21361_21873 (by decide)

set_option maxRecDepth 12000 in
private theorem block_21873_22385 : blockNumerator 21873 512 = 271079 := by decide
private theorem prefix_22385 : blockNumerator 0 22385 = 208072809 :=
  combine_prefix 21873 512 22385 207801730 271079 208072809 (by decide) prefix_21873 block_21873_22385 (by decide)

set_option maxRecDepth 12000 in
private theorem block_22385_22897 : blockNumerator 22385 512 = 273847 := by decide
private theorem prefix_22897 : blockNumerator 0 22897 = 208346656 :=
  combine_prefix 22385 512 22897 208072809 273847 208346656 (by decide) prefix_22385 block_22385_22897 (by decide)

set_option maxRecDepth 12000 in
private theorem block_22897_23409 : blockNumerator 22897 512 = 280871 := by decide
private theorem prefix_23409 : blockNumerator 0 23409 = 208627527 :=
  combine_prefix 22897 512 23409 208346656 280871 208627527 (by decide) prefix_22897 block_22897_23409 (by decide)

set_option maxRecDepth 12000 in
private theorem block_23409_23921 : blockNumerator 23409 512 = 270284 := by decide
private theorem prefix_23921 : blockNumerator 0 23921 = 208897811 :=
  combine_prefix 23409 512 23921 208627527 270284 208897811 (by decide) prefix_23409 block_23409_23921 (by decide)

set_option maxRecDepth 12000 in
private theorem block_23921_24433 : blockNumerator 23921 512 = 256523 := by decide
private theorem prefix_24433 : blockNumerator 0 24433 = 209154334 :=
  combine_prefix 23921 512 24433 208897811 256523 209154334 (by decide) prefix_23921 block_23921_24433 (by decide)

set_option maxRecDepth 12000 in
private theorem block_24433_24945 : blockNumerator 24433 512 = 234849 := by decide
private theorem prefix_24945 : blockNumerator 0 24945 = 209389183 :=
  combine_prefix 24433 512 24945 209154334 234849 209389183 (by decide) prefix_24433 block_24433_24945 (by decide)

set_option maxRecDepth 12000 in
private theorem block_24945_25001 : blockNumerator 24945 56 = 28036 := by decide
private theorem prefix_25001 : blockNumerator 0 25001 = 209417219 :=
  combine_prefix 24945 56 25001 209389183 28036 209417219 (by decide) prefix_24945 block_24945_25001 (by decide)

/-- Verified odd-prime reciprocal sum bound for exponents at most 25000. -/
theorem odd_prime_reciprocal_25000 :
    ∑ p ∈ (Icc 3 25000).filter Nat.Prime, (1 : ℝ)/p < 2.1 := by
  have h := primeReciprocal_bound 25000
  rw [show 25000+1 = 25001 by decide,prefix_25001] at h
  exact h.trans_lt (by norm_num)

/-- Verified odd-prime reciprocal sum bound for exponents at most 6000. -/
theorem odd_prime_reciprocal_6000 :
    ∑ p ∈ (Icc 3 6000).filter Nat.Prime, (1 : ℝ)/p < 1.93 := by
  have h := primeReciprocal_bound 6000
  rw [show 6000+1 = 6001 by decide,prefix_6001] at h
  exact h.trans_lt (by norm_num)

/-- Verified odd-prime reciprocal sum bound for exponents at most 5045. -/
theorem odd_prime_reciprocal_5045 :
    ∑ p ∈ (Icc 3 5045).filter Nat.Prime, (1 : ℝ)/p < 1.907 := by
  have h := primeReciprocal_bound 5045
  rw [show 5045+1 = 5046 by decide,prefix_5046] at h
  exact h.trans_lt (by norm_num)

#print axioms odd_prime_reciprocal_25000
#print axioms odd_prime_reciprocal_6000
#print axioms odd_prime_reciprocal_5045

end BalancedBeta
