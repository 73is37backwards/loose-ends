module
public import problems.kucheriaviy_log_density.lean.GeometricArithmetic
public import problems.kucheriaviy_log_density.lean.DistributionDefs
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

private theorem geom_mul_range_sum (r : ℝ) (n : ℕ) :
    (1-r)*(∑ j∈range n,r^j)=1-r^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring

private theorem oddMass_nonneg_for_denominator {z : ℝ} (hz : 0≤z) (N : ℕ) :
    0≤oddWeightSum z N := by
  unfold oddWeightSum
  exact sum_nonneg fun a _=>weight_nonneg hz a

private theorem totalMass_nonneg_for_denominator {z : ℝ} (hz : 0≤z) (N : ℕ) :
    0≤totalWeight z N := by
  unfold totalWeight
  exact sum_nonneg fun a _=>weight_nonneg hz a

private theorem oddMass_pos_for_denominator {z : ℝ} (hz : 0≤z) {N : ℕ} (hN : 0<N) :
    0<oddWeightSum z N := by
  classical
  unfold oddWeightSum
  have h1 : (1:ℕ)∈(Icc 1 N).filter Odd := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hN⟩,by decide⟩
  exact (show 0<weight z 1 by simp [weight,Omega]).trans_le
    (single_le_sum (fun a _=>weight_nonneg hz a) h1)

private theorem totalMass_pos_for_denominator {z : ℝ} (hz : 0≤z) {N : ℕ} (hN : 0<N) :
    0<totalWeight z N := by
  unfold totalWeight
  have h1 : (1:ℕ)∈Icc 1 N := mem_Icc.mpr ⟨le_rfl,hN⟩
  exact (show 0<weight z 1 by simp [weight,Omega]).trans_le
    (single_le_sum (fun a _=>weight_nonneg hz a) h1)

/-- Exact geometric squeeze for the subcritical total mass. The lower cutoff
is arbitrary; in particular this does not need J≤dyad N as an extra premise. -/
theorem subcritical_geometric_comparison {z : ℝ} (hz : 0≤z) (hz2 : z<2)
    {N J M : ℕ} (hM : M≤N/2^J) :
    (1-(z/2)^(J+1))*oddWeightSum z M≤(1-z/2)*totalWeight z N ∧
      (1-z/2)*totalWeight z N≤oddWeightSum z N := by
  let r := z/2
  have hr0 : 0≤r := by dsimp [r]; linarith
  have hr1 : 0<1-r := by dsimp [r]; linarith
  have hcut : ∀ j∈range (J+1), M≤N/2^j := by
    intro j hj
    have hjJ : j≤J := Nat.le_of_lt_succ (mem_range.mp hj)
    apply hM.trans
    apply (Nat.le_div_iff_mul_le (by positivity : 0<(2:ℕ)^j)).mpr
    calc
      (N/2^J)*2^j≤(N/2^J)*2^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hjJ)
      _≤N := Nat.div_mul_le_self _ _
  have hl : (∑ j∈range (J+1),r^j)*oddWeightSum z M≤totalWeight z N := by
    rw [weight_iteration z N (J+1),sum_mul]
    change (∑ j∈range (J+1),r^j*oddWeightSum z M)≤
      (∑ j∈range (J+1),r^j*oddWeightSum z (N/2^j))+r^(J+1)*totalWeight z (N/2^(J+1))
    have hsum : (∑ j∈range (J+1),r^j*oddWeightSum z M)≤
        ∑ j∈range (J+1),r^j*oddWeightSum z (N/2^j) :=
      sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (oddWeight_mono hz (hcut j hj)) (pow_nonneg hr0 _)
    have hrem := mul_nonneg (pow_nonneg hr0 (J+1)) (totalMass_nonneg_for_denominator hz (N/2^(J+1)))
    linarith
  have hu : totalWeight z N≤(∑ j∈range (dyad N+1),r^j)*oddWeightSum z N := by
    rw [weight_dyadic_sum, sum_mul]
    change (∑ j∈range (dyad N+1),r^j*oddWeightSum z (N/2^j))≤
      ∑ j∈range (dyad N+1),r^j*oddWeightSum z N
    exact sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (oddWeight_mono hz (Nat.div_le_self _ _)) (pow_nonneg hr0 _)
  change (1-r^(J+1))*oddWeightSum z M≤(1-r)*totalWeight z N ∧
    (1-r)*totalWeight z N≤oddWeightSum z N
  constructor
  · calc
      _ = (1-r)*((∑ j∈range (J+1),r^j)*oddWeightSum z M) := by
        rw [←mul_assoc,geom_mul_range_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hr1.le
  · calc
      _ ≤ (1-r)*((∑ j∈range (dyad N+1),r^j)*oddWeightSum z N) := mul_le_mul_of_nonneg_left hu hr1.le
      _ = (1-r^(dyad N+1))*oddWeightSum z N := by rw [←mul_assoc,geom_mul_range_sum]
      _ ≤ 1*oddWeightSum z N := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr0 (dyad N+1)]) (oddMass_nonneg_for_denominator hz N)
      _ = _ := one_mul _

/-- If the geometric scale times the cutoff diverges, its discarded tail
vanishes even while z varies toward 2. -/
theorem subcritical_geometric_tail {z : ℕ→ℝ} {J : ℕ→ℕ}
    (hz : ∀ᶠ N in atTop,0≤z N ∧ z N<2)
    (hscale : Tendsto (fun N=>(1-z N/2)*((J N+1:ℕ):ℝ)) atTop atTop) :
    Tendsto (fun N=>(z N/2)^(J N+1)) atTop (𝓝 0) := by
  have he : Tendsto (fun N=>Real.exp (-((1-z N/2)*((J N+1:ℕ):ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [hz] with N hN
    exact pow_nonneg (by linarith [hN.1]) _
  · filter_upwards [hz] with N hN
    have hr0 : 0≤z N/2 := by linarith [hN.1]
    have hr : z N/2≤Real.exp (-(1-z N/2)) := by linarith [Real.add_one_le_exp (-(1-z N/2))]
    calc
      _≤(Real.exp (-(1-z N/2)))^(J N+1) := pow_le_pow_left₀ hr0 hr _
      _=_ := by rw [←Real.exp_nat_mul]; congr 1; ring

/-- The subcritical denominator has the asymptotic geometric factor provided
that the odd mass is stable at the chosen moving cutoff. -/
theorem subcritical_denominator_ratio {z : ℕ→ℝ} {J M : ℕ→ℕ}
    (hz : ∀ᶠ N in atTop,0≤z N ∧ z N<2)
    (hM : ∀ᶠ N in atTop,M N≤N/2^(J N))
    (hO : Tendsto (fun N=>oddWeightSum (z N) (M N)/oddWeightSum (z N) N) atTop (𝓝 1))
    (htail : Tendsto (fun N=>(z N/2)^(J N+1)) atTop (𝓝 0)) :
    Tendsto (fun N=>(1-z N/2)*totalWeight (z N) N/oddWeightSum (z N) N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N=>1-(z N/2)^(J N+1)) atTop (𝓝 (1-0:ℝ)) := tendsto_const_nhds.sub htail
  simp only [sub_zero] at h1
  have hlo : Tendsto (fun N=>(1-(z N/2)^(J N+1))*(oddWeightSum (z N) (M N)/oddWeightSum (z N) N)) atTop (𝓝 1) := by
    simpa using h1.mul hO
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hz,hM,eventually_gt_atTop (0:ℕ)] with N hN hMN hN0
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (subcritical_geometric_comparison hN.1 hN.2 hMN).1
      (oddMass_nonneg_for_denominator hN.1 N)
  · filter_upwards [hz,hM,eventually_gt_atTop (0:ℕ)] with N hN hMN hN0
    apply (div_le_iff₀ (oddMass_pos_for_denominator hN.1 hN0)).2
    simpa using (subcritical_geometric_comparison hN.1 hN.2 hMN).2

/-- Adjoining the prime two introduces exactly the geometric factor. -/
theorem normalizer_selectedRatio_cons_two {d : ℕ} (z : ℝ) (p : Fin d→ℕ) :
    normalizer (selectedRatio z (Fin.cons 2 p)) = normalizer (selectedRatio z p)/(1-z/2) := by
  unfold normalizer selectedRatio
  rw [Fin.prod_univ_succ]
  simp [div_eq_mul_inv, mul_comm]

/-- Generic selected-product prefactor bridge. Instantiate R with the rough
mass or good-core mass to obtain the upper and lower density prefactors. -/
theorem selected_factor_cons_two_tendsto {d : ℕ→ℕ} (p : ∀ N, Fin (d N)→ℕ)
    (z R : ℕ→ℝ) (hz : ∀ᶠ N in atTop,0≤z N ∧ z N<2)
    (hNum : Tendsto (fun N=>normalizer (selectedRatio (z N) (p N))*R N/oddWeightSum (z N) N) atTop (𝓝 1))
    (hDen : Tendsto (fun N=>(1-z N/2)*totalWeight (z N) N/oddWeightSum (z N) N) atTop (𝓝 1)) :
    Tendsto (fun N=>normalizer (selectedRatio (z N) (Fin.cons 2 (p N)))*R N/totalWeight (z N) N) atTop (𝓝 1) := by
  have h := hNum.div hDen (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [hz,eventually_gt_atTop (0:ℕ)] with N hN hN0
  have hO := oddMass_pos_for_denominator hN.1 hN0
  have hS := totalMass_pos_for_denominator hN.1 hN0
  have hε : 0<1-z N/2 := by linarith [hN.2]
  change (normalizer (selectedRatio (z N) (p N))*R N/oddWeightSum (z N) N) /
    ((1-z N/2)*totalWeight (z N) N/oddWeightSum (z N) N) =
    normalizer (selectedRatio (z N) (Fin.cons 2 (p N)))*R N/totalWeight (z N) N
  rw [normalizer_selectedRatio_cons_two]
  field_simp [hO.ne', hS.ne', hε.ne']

end
end Kucheriaviy
