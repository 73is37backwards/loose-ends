module
public import problems.kucheriaviy_log_density.lean.GeometricMassSandwich
public import problems.kucheriaviy_log_density.lean.GeometricRankNormalization
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

theorem roughOddMass_positive {d N : ℕ} {p : Fin d→ℕ} (hp : ∀ i,(p i).Prime)
    {z : ℝ} (hz : 0≤z) (hN : 1≤N) : 0<roughOddMass z p N := by
  have hmem : 1∈roughOddSet p N := by
    refine mem_roughOddSet.mpr ⟨mem_roughSet.mpr ⟨mem_Icc.mpr ⟨le_rfl,hN⟩,by norm_num,?_⟩,by decide⟩
    intro i hi
    have hh := Nat.dvd_one.mp hi
    have hp' := (hp i).two_le
    omega
  have h := Finset.single_le_sum (f:=weight z) (fun b _=>weight_nonneg hz b) hmem
  have h1 : weight z 1=1 := by simp [weight,Omega]
  rw [h1] at h
  exact zero_lt_one.trans_le h

theorem oddWeightSum_positive {z : ℝ} (hz : 0≤z) {N : ℕ} (hN : 1≤N) :
    0<oddWeightSum z N := by
  classical
  unfold oddWeightSum
  have hmem : 1∈(Icc 1 N).filter Odd := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hN⟩,by decide⟩
  have h := Finset.single_le_sum (f:=weight z) (fun b _=>weight_nonneg hz b) hmem
  have h1 : weight z 1=1 := by simp [weight,Omega]
  rw [h1] at h
  exact zero_lt_one.trans_le h

/-- Finite product upper/lower bounds for the odd harmonic mass at a truncated endpoint. -/
theorem oddProduct_ratio_bounds {d N X : ℕ} {p : Fin d→ℕ}
    (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) (hodd : ∀ i,Odd (p i))
    {z : ℝ} (hz : 0≤z) (hq1 : ∀ i,selectedRatio z p i<1) (hN : 1≤N) (hX : X≤N)
    (B : Finset ℕ) (E : Finset (Fin d→ℕ))
    (hB : ∀ b∈B,selectedRough p b) (hBodd : ∀ b∈B,Odd b)
    (hcut : ∀ b∈B,∀ e∈E,b*primeMonomial p e≤X) :
    ((∑ b∈B,weight z b)/roughOddMass z p N) *
        ((∑ e∈E,vectorWeight (selectedRatio z p) e)/normalizer (selectedRatio z p)) ≤
      oddWeightSum z X/(normalizer (selectedRatio z p)*roughOddMass z p N) ∧
    oddWeightSum z X/(normalizer (selectedRatio z p)*roughOddMass z p N)≤1 := by
  have hn := normalizer_pos (selectedRatio z p) hq1
  have hr := roughOddMass_positive hp hz hN
  have hden := mul_pos hn hr
  constructor
  · have hl := oddWeight_selected_lower hp hinj hodd hz B E hB hBodd hcut
    rw [div_mul_div_comm,mul_comm (roughOddMass z p N) (normalizer _)]
    exact div_le_div_of_nonneg_right hl hden.le
  · apply (div_le_iff₀ hden).2
    rw [one_mul]
    exact (oddWeight_mono hz hX).trans (oddWeight_selected_upper hp hinj hz hq1 N)

/-- If both the rough-core mass and the small-prime product mass survive their
truncations with relative probability approaching one, so does the actual odd mass. -/
theorem oddProduct_ratio_one (d X : ℕ→ℕ) (p : ∀ N, Fin (d N)→ℕ)
    (z : ℕ→ℝ) (B : ℕ→Finset ℕ) (E : ∀ N, Finset (Fin (d N)→ℕ))
    (hp : ∀ N i,(p N i).Prime) (hinj : ∀ N,Function.Injective (p N))
    (hodd : ∀ N i,Odd (p N i)) (hz : ∀ N,0≤z N)
    (hq1 : ∀ N i,selectedRatio (z N) (p N) i<1)
    (hX : ∀ᶠ N in atTop,X N≤N)
    (hB : ∀ N b,b∈B N→selectedRough (p N) b)
    (hBodd : ∀ N b,b∈B N→Odd b)
    (hcut : ∀ᶠ N in atTop,∀ b∈B N,∀ e∈E N,b*primeMonomial (p N) e≤X N)
    (hRratio : Tendsto (fun N=>(∑ b∈B N,weight (z N) b)/roughOddMass (z N) (p N) N) atTop (𝓝 1))
    (hEratio : Tendsto (fun N=>(∑ e∈E N,vectorWeight (selectedRatio (z N) (p N)) e)/
      normalizer (selectedRatio (z N) (p N))) atTop (𝓝 1)) :
    Tendsto (fun N=>oddWeightSum (z N) (X N)/
      (normalizer (selectedRatio (z N) (p N))*roughOddMass (z N) (p N) N)) atTop (𝓝 1) := by
  have hprod : Tendsto (fun N=>((∑ b∈B N,weight (z N) b)/roughOddMass (z N) (p N) N) *
      ((∑ e∈E N,vectorWeight (selectedRatio (z N) (p N)) e)/
      normalizer (selectedRatio (z N) (p N)))) atTop (𝓝 1) := by
    simpa using hRratio.mul hEratio
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ),hX,hcut] with N hN hXN hcutN
    exact (oddProduct_ratio_bounds (hp N) (hinj N) (hodd N) (hz N) (hq1 N) hN hXN
      (B N) (E N) (hB N) (hBodd N) hcutN).1
  · filter_upwards [eventually_ge_atTop (1:ℕ),hX,hcut] with N hN hXN hcutN
    exact (oddProduct_ratio_bounds (hp N) (hinj N) (hodd N) (hz N) (hq1 N) hN hXN
      (B N) (E N) (hB N) (hBodd N) hcutN).2

end
end Kucheriaviy
