module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensCore
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Occupancy
open Finset
open scoped BigOperators
noncomputable section

def lowerPrimes (j:ℕ) : Finset ℕ := logPrimes (Real.exp (j:ℝ))
theorem lowerPrimes_mono : Monotone lowerPrimes := by
  intro j k hj
  exact logPrimes_mono (Real.exp_le_exp.mpr (by exact_mod_cast hj))
theorem lowerPrimes_zero : lowerPrimes 0={2} := by
  ext p
  simp only [lowerPrimes,Nat.cast_zero,Real.exp_zero,mem_logPrimes,mem_singleton]
  constructor
  · rintro ⟨hp,hl⟩
    have H := (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hl
    have H' : (p:ℝ)<3 := H.trans_lt Real.exp_one_lt_three
    have H'' : p<3 := by exact_mod_cast H'
    exact le_antisymm (by omega) hp.two_le
  · rintro rfl
    exact ⟨Nat.prime_two,(Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le⟩

def lowerMean (j k:ℕ) : ℝ := ∑ p∈lowerPrimes k \ lowerPrimes j, 2/((p:ℝ)+1)

/-- The tilted mean over any consecutive grid blocks differs from twice
the number of blocks by an absolute bounded error. -/
theorem tilted_mean (hM:MertensRecipQuant) :
    ∃ C:ℝ,0≤C ∧ ∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C := by
  obtain ⟨B,K,hK0,hK⟩:=hM
  let T:=∑' p:ℕ,2/(p:ℝ)^2
  have hs : Summable (fun p:ℕ=>2/(p:ℝ)^2) := by
    have H := (Real.summable_one_div_nat_pow.mpr (show 1<2 by decide)).mul_left (2:ℝ)
    simpa [div_eq_mul_inv] using H
  have hT : 0≤T := tsum_nonneg (fun _=>by positivity)
  refine ⟨4*K+T,by positivity,?_⟩
  intro j k hj
  have hA (n:ℕ) : |primeRecipLog (Real.exp (n:ℝ))-(n:ℝ)-B|≤K := by
    have he : (1:ℝ)≤Real.exp (n:ℝ) := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (Nat.cast_nonneg _)
    have hlog: Real.log 2≤Real.exp (n:ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr Real.exp_one_gt_two.le |>.trans he
    have H := hK _ hlog
    rw [Real.log_exp] at H
    exact H.trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hK0 (show 0≤(Real.exp (n:ℝ))^2-1 by nlinarith)])
  have hrec : ∑ p∈lowerPrimes k \ lowerPrimes j, 1/(p:ℝ) =
      primeRecipLog (Real.exp (k:ℝ))-primeRecipLog (Real.exp (j:ℝ)) := by
    unfold primeRecipLog
    change _ = (∑ p∈lowerPrimes k,1/(p:ℝ))-(∑ p∈lowerPrimes j,1/(p:ℝ))
    rw [←sum_sdiff (lowerPrimes_mono hj)]
    ring
  let E := ∑ p∈lowerPrimes k \ lowerPrimes j, (2/(p:ℝ)-2/((p:ℝ)+1))
  have hE : 0≤E ∧ E≤T := by
    have hpoint (p:ℕ) (hp:p∈lowerPrimes k \ lowerPrimes j) :
        0≤2/(p:ℝ)-2/((p:ℝ)+1) ∧ 2/(p:ℝ)-2/((p:ℝ)+1)≤2/(p:ℝ)^2 := by
      have hp0 : 0<(p:ℝ) := by exact_mod_cast (mem_logPrimes.mp (mem_sdiff.mp hp).1).1.pos
      have hp1 : 0<(p:ℝ)+1 := by positivity
      have he : 2/(p:ℝ)-2/((p:ℝ)+1)=2/((p:ℝ)*((p:ℝ)+1)) := by field_simp; ring
      rw [he]
      exact ⟨by positivity,div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)⟩
    exact ⟨sum_nonneg (fun p hp=>(hpoint p hp).1),
      (sum_le_sum (fun p hp=>(hpoint p hp).2)).trans (hs.sum_le_tsum _ (fun _ _=>by positivity))⟩
  have he : lowerMean j k=2*(primeRecipLog (Real.exp (k:ℝ))-primeRecipLog (Real.exp (j:ℝ)))-E := by
    rw [←hrec]
    unfold E lowerMean
    rw [sum_sub_distrib,mul_sum]
    simp_rw [mul_one_div]
    ring
  rw [he]
  have H := abs_le.mp (hA j)
  have H' := abs_le.mp (hA k)
  exact abs_le.mpr ⟨by linarith [hE.2,H.2,H'.1],by linarith [hE.1,H.1,H'.2,hT]⟩

#print axioms lowerPrimes_zero
#print axioms tilted_mean
end
end Occupancy

