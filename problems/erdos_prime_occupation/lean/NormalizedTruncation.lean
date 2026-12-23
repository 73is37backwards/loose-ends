module
public import problems.erdos_prime_occupation.lean.Cutoff
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

theorem partialOccupation_bound (A:Finset ℕ) (N:ℕ) : partialOccupation A N≤N := by
  rw [partialOccupation_eq_rankHits]
  exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)

/-- Deterministic normalized truncation error away from the lower cutoff. -/
theorem normalized_truncation (n N:ℕ) (L:ℝ) (hn:2≤n) (hN:0<N)
    (huN:(N:ℝ)≤Real.log (Real.log n)) (huL:Real.log (Real.log n)≤L) :
    |occupationNormalized n-(partialOccupation n.primeFactors N:ℝ)/Real.sqrt N|
    ≤ 2*(L-(N:ℝ))/Real.sqrt N := by
  let u:=Real.log (Real.log n)
  let H:ℝ:=primeOccupation n
  let P:ℝ:=partialOccupation n.primeFactors N
  have hnR : 0<(N:ℝ) := by exact_mod_cast hN
  have hu : 0<u := hnR.trans_le huN
  have hP0:0≤P := by dsimp [P]; positivity
  have hPN:P≤(N:ℝ) := by dsimp [P]; exact_mod_cast partialOccupation_bound n.primeFactors N
  have hPH:P≤H := by dsimp [P,H]; exact_mod_cast partialOccupation_le_total n N
  have hsubN : N≤⌊u⌋₊ := (Nat.le_floor_iff hu.le).mpr huN
  have hfloor: (⌊u⌋₊:ℝ)≤u := Nat.floor_le hu.le
  have Htr := primeOccupation_truncation n N hn
  have HtrR : H≤P+((⌊u⌋₊:ℕ):ℝ)-N := by
    have H' : H≤P+((⌊u⌋₊-N:ℕ):ℝ) := by dsimp [P,H,u]; exact_mod_cast Htr
    rw [Nat.cast_sub hsubN] at H'
    linarith
  have huDiff : H-P≤L-(N:ℝ) := by linarith
  have hs : Real.sqrt (N:ℝ)≤Real.sqrt u := Real.sqrt_le_sqrt huN
  have hsN:0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hnR
  have hsu:0<Real.sqrt u := Real.sqrt_pos.2 hu
  have hA : (H-P)/Real.sqrt u≤(L-(N:ℝ))/Real.sqrt N := by
    calc
      _ ≤ (H-P)/Real.sqrt N := div_le_div_of_nonneg_left (sub_nonneg.mpr hPH) hsN hs
      _ ≤ _ := div_le_div_of_nonneg_right huDiff hsN.le
  have hB : P*(1/Real.sqrt N-1/Real.sqrt u)≤(L-(N:ℝ))/Real.sqrt N := by
    have hdiff : 0≤1/Real.sqrt N-1/Real.sqrt u := sub_nonneg.mpr (one_div_le_one_div_of_le hsN hs)
    calc
      _ ≤ (N:ℝ)*(1/Real.sqrt N-1/Real.sqrt u) := mul_le_mul_of_nonneg_right hPN hdiff
      _ ≤ (u-(N:ℝ))/Real.sqrt N := by
        have hsqN:=Real.sq_sqrt hnR.le
        have hsqu:=Real.sq_sqrt hu.le
        apply (le_div_iff₀ hsN).mpr
        have eq : (N:ℝ)*(1/Real.sqrt N-1/Real.sqrt u)*Real.sqrt N =
            (N:ℝ)*(Real.sqrt u-Real.sqrt N)/Real.sqrt u := by field_simp [hsN.ne',hsu.ne']
        rw [eq,div_le_iff₀ hsu]
        have h1 := mul_nonneg (sub_nonneg.mpr hs) (show 0≤(Real.sqrt u)^2-(Real.sqrt (N:ℝ))^2 by nlinarith)
        have h2 := mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hsN.le hsu.le)
        nlinarith
      _ ≤ _ := by gcongr
  change |H/Real.sqrt u-P/Real.sqrt N|≤_
  have hC:0≤(H-P)/Real.sqrt u := div_nonneg (sub_nonneg.mpr hPH) hsu.le
  have hD:0≤P*(1/Real.sqrt N-1/Real.sqrt u) := by
    exact mul_nonneg hP0 (sub_nonneg.mpr (one_div_le_one_div_of_le hsN hs))
  have heq : H/Real.sqrt u-P/Real.sqrt N =
      (H-P)/Real.sqrt u-P*(1/Real.sqrt N-1/Real.sqrt u) := by ring
  rw [heq]
  rw [show 2*(L-(N:ℝ))/Real.sqrt N=2*((L-(N:ℝ))/Real.sqrt N) by ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms normalized_truncation
end
end PrimeOccupation


