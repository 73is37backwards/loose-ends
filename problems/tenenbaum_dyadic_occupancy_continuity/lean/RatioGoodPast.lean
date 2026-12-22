module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.GoodPast
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensTail
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.LogMass
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PairEnergy

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory
namespace Occupancy
noncomputable section
open ErdosHall

/-- Quantitative large-measure, bounded-support past in the finite
random-prime product. All newly used probability and Fourier estimates
are proved; the only analytic input is quantitative reciprocal Mertens. -/
theorem ratio_good_past (H : ℕ) (hH : 2≤H) (η ε : ℝ)
    (hη : 0<η) (hε : 0<ε) (hM : MertensRecipQuant) :
    ∃ b:ℝ,0<b ∧ ∃ w:ℕ,2≤w ∧ ∃ t₀:ℝ,0<t₀ ∧
      ∀ t≥t₀, 1-ε≤eventProb (Finset.univ.filter
        (fun ω:PrimeBits (tailPrimes H t) =>
          b*t≤ratioLength (tailPrimes H t) ω η ∧ selectedLogMass (tailPrimes H t) ω≤(w:ℝ)*t)) := by
  classical
  let T : ℝ := 1/η
  have hT : 0<T := div_pos one_pos hη
  have hηT : T⁻¹=η := by simp [T,one_div]
  let Hlog := Real.log (H:ℝ)
  have hHlog : 0<Hlog := Real.log_pos (by exact_mod_cast (show 1<H by omega))
  obtain ⟨M,hM0,hgrid,hcos⟩ := quantitative_tail_controls H hH T hT hM
  obtain ⟨Mlog,hMlog0,hlog⟩ := weighted_log_mass H hH hM
  obtain ⟨b,hb,w,hw,t₀,ht₀,hgood⟩ :=
    good_past_parameters Hlog T M M Mlog ε hHlog hT hM0 hε
  refine ⟨b,hb,w,hw,max t₀ Hlog,ht₀.trans_le (le_max_left _ _),?_⟩
  intro t ht
  have ht0 : t₀≤t := (le_max_left _ _).trans ht
  have htH : Hlog≤t := (le_max_right _ _).trans ht
  have htpos : 0<t := ht₀.trans_le ht0
  let P := tailPrimes H t
  have hp : ∀ i : P, 2 ≤ i.val := by
    intro i
    exact (mem_tailPrimes.mp i.property).1.two_le
  have h := hgood P hp t ht0 ?_ ?_ (hlog t htH) ?_
  · simpa only [hηT] using h
  · intro j hj
    have hj₁ : j≤⌊Real.log (t/Hlog)⌋₊ := by
      have hh := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    have hlog0 : 0≤Real.log (t/Hlog) := Real.log_nonneg
      ((le_div_iff₀ hHlog).mpr (by simpa using htH))
    have hj₂ : (j:ℝ)≤Real.log (t/Hlog) :=
      (Nat.cast_le.mpr hj₁).trans (Nat.floor_le hlog0)
    have hE := Real.exp_le_exp.mpr hj₂
    rw [Real.exp_log (div_pos htpos hHlog)] at hE
    have hcut : Hlog≤gridCut t j := by
      rw [gridCut,Real.exp_neg,←div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr
        (by simpa [mul_comm] using (le_div_iff₀ hHlog).mp hE)
    exact hgrid t j hcut
  · intro θ hθ hθT hz
    let z := max Hlog θ⁻¹
    have hzH : Hlog≤z := le_max_left _ _
    have hzθ : θ⁻¹≤z := le_max_right _ _
    have hcut : 1≤θ*z := by
      have H' := mul_le_mul_of_nonneg_left hzθ hθ.le
      simpa [mul_inv_cancel₀ hθ.ne'] using H'
    have hcut2 : 1≤(2*θ)*z := by nlinarith
    exact ⟨(abs_le.mp (hcos z t θ hzH hz hθ (by linarith) hcut)).2,
      (abs_le.mp (hcos z t (2*θ) hzH hz (by positivity) (by linarith) hcut2)).2⟩
  · intro ω
    have h := ratio_length_energy P ω η hη (fun i=>by have := hp i;omega)
    change 1≤4*ratioLength P ω η*(∫ θ in Set.Icc (-T) T,(ratioChar P ω θ)^2) at h
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -T≤T by linarith),
      prime_full_energy] at h
    rw [hηT]
    nlinarith

#print axioms ratio_good_past

end
end Occupancy

