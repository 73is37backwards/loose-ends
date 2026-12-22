module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Phase
public import Mathlib.Tactic

@[expose] public section
open Finset
namespace Occupancy
noncomputable section

def floorBins (n:ℕ) : Finset ℤ := n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)⌋)
def lowerBins (n:ℕ) : Finset ℤ := n.divisors.image (fun d:ℕ=>⌈Real.logb 2 (d:ℝ)⌉-1)

theorem log_power_two (k:ℕ) : Real.logb 2 ((2^k:ℕ):ℝ)=(k:ℝ) := by
  rw [Nat.cast_pow,Real.logb_pow]
  norm_num [Real.logb_self_eq_one]

theorem log_integer_power_two (d:ℕ) (hd:0<d) (k:ℤ)
    (hk:Real.logb 2 (d:ℝ)=(k:ℝ)) :
    0≤k ∧ d=2^k.toNat := by
  have hnon : 0 ≤ Real.logb 2 (d:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  have hk0 : 0≤k := by rw [hk] at hnon; exact_mod_cast hnon
  refine ⟨hk0,?_⟩
  have he : Real.logb 2 ((2^k.toNat:ℕ):ℝ)=Real.logb 2 (d:ℝ) := by
    rw [log_power_two,hk]
    exact_mod_cast Int.toNat_of_nonneg hk0
  have h1 : (0:ℝ)<((2^k.toNat:ℕ):ℝ) := by exact_mod_cast Nat.pow_pos (by decide : 0<2)
  have h2 : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  exact_mod_cast (Real.logb_injOn_pos (by norm_num : (1:ℝ)<2)) h2 h1 he.symm

theorem floor_lower_eq_or_power (d:ℕ) (hd:0<d) :
    ⌈Real.logb 2 (d:ℝ)⌉-1=⌊Real.logb 2 (d:ℝ)⌋ ∨
      ∃ k:ℕ,d=2^k := by
  by_cases h : Real.logb 2 (d:ℝ)∈Set.range Int.cast
  · obtain ⟨k,hk⟩:=h
    exact Or.inr ⟨k.toNat,(log_integer_power_two d hd k hk.symm).2⟩
  · left
    rw [(Int.ceil_eq_floor_add_one_iff_notMem _).mpr h]
    omega

theorem lower_only_neg_one (n:ℕ) :
    lowerBins n \ floorBins n ⊆ {-1} := by
  intro i hi
  obtain ⟨hlo,hf⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hlo
  rcases floor_lower_eq_or_power d (Nat.pos_of_mem_divisors hd) with he|⟨k,rfl⟩
  · exact False.elim (hf (Finset.mem_image.mpr ⟨d,hd,he.symm⟩))
  · rw [log_power_two]
    simp only [Int.ceil_natCast,Finset.mem_singleton]
    cases k with
    | zero => norm_num
    | succ k =>
      exfalso
      apply hf
      refine Finset.mem_image.mpr ⟨2^k,Nat.mem_divisors.mpr ⟨?_,(Nat.mem_divisors.mp hd).2⟩,?_⟩
      · exact (pow_dvd_pow 2 (by omega)).trans (Nat.mem_divisors.mp hd).1
      · rw [log_power_two,Int.floor_natCast,log_power_two,Int.ceil_natCast]
        push_cast
        omega

theorem floor_only_unique (n:ℕ) :
    (floorBins n \ lowerBins n).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hfi,hni⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨hfj,hnj⟩:=Finset.mem_sdiff.mp hj
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hfi
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hfj
  rcases floor_lower_eq_or_power d (Nat.pos_of_mem_divisors hd) with h|⟨k,rfl⟩
  · exact False.elim (hni (Finset.mem_image.mpr ⟨d,hd,h⟩))
  rcases floor_lower_eq_or_power e (Nat.pos_of_mem_divisors he) with h|⟨l,rfl⟩
  · exact False.elim (hnj (Finset.mem_image.mpr ⟨e,he,h⟩))
  rw [log_power_two,log_power_two,Int.floor_natCast,Int.floor_natCast]
  rcases lt_trichotomy k l with h|rfl|h
  · exfalso
    apply hni
    refine Finset.mem_image.mpr ⟨2^(k+1),Nat.mem_divisors.mpr ⟨?_,(Nat.mem_divisors.mp he).2⟩,?_⟩
    · exact (pow_dvd_pow 2 (by omega)).trans (Nat.mem_divisors.mp he).1
    · rw [log_power_two,Int.ceil_natCast,log_power_two,Int.floor_natCast]
      push_cast
      omega
  · rfl
  · exfalso
    apply hnj
    refine Finset.mem_image.mpr ⟨2^(l+1),Nat.mem_divisors.mpr ⟨?_,(Nat.mem_divisors.mp hd).2⟩,?_⟩
    · exact (pow_dvd_pow 2 (by omega)).trans (Nat.mem_divisors.mp hd).1
    · rw [log_power_two,Int.ceil_natCast,log_power_two,Int.floor_natCast]
      push_cast
      omega

theorem dyadic_convention_error (n:ℕ) :
    |((floorBins n).card:ℝ)-(lowerBins n).card|≤1 := by
  have H := floor_only_unique n
  have H' := Finset.card_le_card (lower_only_neg_one n)
  simp only [Finset.card_singleton] at H'
  have e1 := Finset.card_sdiff_add_card_inter (floorBins n) (lowerBins n)
  have e2 := Finset.card_sdiff_add_card_inter (lowerBins n) (floorBins n)
  rw [Finset.inter_comm (lowerBins n)] at e2
  rw [abs_le]
  exact ⟨by exact_mod_cast (show -1≤((floorBins n).card:ℤ)-(lowerBins n).card by omega),
    by exact_mod_cast (show ((floorBins n).card:ℤ)-(lowerBins n).card≤1 by omega)⟩

theorem lowerBins_mem (n:ℕ) (i:ℤ) :
    i∈lowerBins n ↔ ∃ d∈n.divisors,(2:ℝ)^i < (d:ℝ) ∧ (d:ℝ) ≤ (2:ℝ)^(i+1) := by
  constructor
  · intro hi
    obtain ⟨d,hd,h⟩:=Finset.mem_image.mp hi
    have hceil : ⌈Real.logb 2 (d:ℝ)⌉=i+1 := by omega
    obtain ⟨h1,h2⟩:=Int.ceil_eq_iff.mp hceil
    push_cast at h1 h2
    have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    refine ⟨d,hd,?_,?_⟩
    · rw [←Real.rpow_intCast]
      exact (Real.lt_logb_iff_rpow_lt (by norm_num) hd0).mp (by linarith)
    · rw [←Real.rpow_intCast]
      exact (Real.logb_le_iff_le_rpow (by norm_num) hd0).mp (by push_cast; linarith)
  · rintro ⟨d,hd,h1,h2⟩
    have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [←Real.rpow_intCast] at h1 h2
    have a1 := (Real.lt_logb_iff_rpow_lt (by norm_num) hd0).mpr h1
    have a2 := (Real.logb_le_iff_le_rpow (by norm_num) hd0).mpr h2
    have hc : ⌈Real.logb 2 (d:ℝ)⌉=i+1 := Int.ceil_eq_iff.mpr ⟨by push_cast;linarith, a2⟩
    exact Finset.mem_image.mpr ⟨d,hd,by omega⟩

theorem floorBins_card_phase_zero (n:ℕ) :
    (floorBins n).card=(phaseBins (divisorCenters n) 0).card := by
  have he : floorBins n=(phaseBins (divisorCenters n) 0).map
      ⟨fun i:ℕ=> (i:ℤ),fun _ _ h=>Int.ofNat.inj h⟩ := by
    unfold floorBins phaseBins divisorCenters
    rw [Finset.image_image,Finset.map_eq_image,Finset.image_image]
    apply Finset.image_congr
    intro d hd
    simp only [Function.comp_apply,add_zero]
    apply Int.floor_eq_iff.mpr
    have hnon : 0≤Real.logb 2 (d:ℝ) := Real.logb_nonneg (by norm_num)
      (by exact_mod_cast Nat.pos_of_mem_divisors hd)
    exact ⟨by exact_mod_cast Nat.floor_le hnon,by exact_mod_cast Nat.lt_floor_add_one (Real.logb 2 (d:ℝ))⟩
  rw [he,Finset.card_map]

theorem normalized_dyadic_error (n:ℕ) (hn:0<n) :
    |((phaseBins (divisorCenters n) 0).card:ℝ)/(n.divisors.card:ℝ)-
        ((lowerBins n).card:ℝ)/(n.divisors.card:ℝ)| ≤ 1/(n.divisors.card:ℝ) := by
  rw [←floorBins_card_phase_zero,←sub_div,abs_div]
  have hc : (0:ℝ)<n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  rw [abs_of_pos hc]
  exact div_le_div_of_nonneg_right (dyadic_convention_error n) hc.le

#print axioms dyadic_convention_error
#print axioms lowerBins_mem
#print axioms normalized_dyadic_error
end
end Occupancy
