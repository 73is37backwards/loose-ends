module
public import problems.kucheriaviy_log_density.lean.DyadicRoughShell

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset

def roughMomentCoefficient (z : ℝ) (t : ℕ) : ℝ :=
  2*z*(Real.log (4*(t:ℝ)^3)+1/((t:ℝ)*Real.log 2)^2)

theorem dyadic_roughMoment_bound (rs : RosserSchoenfeldBounds) {z : ℝ} (hz : 0≤z)
    (hz' : z≤5/2) (N t : ℕ) (ht : 10≤t) (hL : t^4≤dyad N) :
    roughMoment z (2^(dyad N/t^3)) N ≤ roughMomentCoefficient z t * roughMassCutoff z (2^(dyad N/t^3)) N := by
  let L : ℕ := dyad N
  let y : ℕ := L/t^3
  let Y : ℕ := 2^y
  have ht0 : 0<t := by omega
  have ht0' : 0<(t:ℝ) := by exact_mod_cast ht0
  have hL0 : 0<L := (pow_pos ht0 4).trans_le hL
  have hN0 : 0<N := by
    by_contra! h
    have he : N=0 := by omega
    simp [he,dyad,Nat.log_zero_right,L] at hL0
  have hN1 : 1<N := by
    by_contra! h
    have he : N=1 := by omega
    simp [he,dyad,L] at hL0
  have ht3 : 0<t^3 := by positivity
  have hy : t≤y := (Nat.le_div_iff_mul_le ht3).mpr (by simpa [pow_succ',mul_comm] using hL)
  have hy0 : 0<y := ht0.trans_le hy
  have hy0' : 0<(y:ℝ) := by exact_mod_cast hy0
  have hyL : y≤L := Nat.div_le_self _ _
  have hYN : Y≤N := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hyL).trans (Nat.pow_log_le_self _ hN0.ne')
  have hY : 319≤Y := (show 319≤(2:ℕ)^10 by decide).trans (Nat.pow_le_pow_right (by decide) (ht.trans hy))
  have hY' : (319:ℝ)≤Y := by exact_mod_cast hY
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogY : Real.log (Y:ℝ)=(y:ℝ)*Real.log 2 := by dsimp [Y]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hlogY0 : 0<Real.log (Y:ℝ) := by rw [hlogY]; positivity
  have hlogN0 : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hy' : (t:ℝ)≤y := by exact_mod_cast hy
  have hterm3 : 1/(Real.log (Y:ℝ))^2 ≤ 1/((t:ℝ)*Real.log 2)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [hlogY]
    exact mul_le_mul_of_nonneg_right hy' hlog2.le
  have hdivfloor : (L:ℝ)+1≤ 4*(t:ℝ)^3*y := by
    have hrem := Nat.mod_lt L ht3
    have hmod := Nat.mod_add_div L (t^3)
    have he : (L:ℝ) = ((L%(t^3):ℕ):ℝ) + (t:ℝ)^3*y := by exact_mod_cast hmod.symm
    have hr : ((L%(t^3):ℕ):ℝ)+1≤(t:ℝ)^3 := by exact_mod_cast (Nat.succ_le_of_lt hrem)
    have hy1 : (1:ℝ)≤y := by exact_mod_cast (show 1≤y by omega)
    nlinarith only [he,hr,mul_nonneg (show 0≤(t:ℝ)^3 by positivity) (sub_nonneg.mpr hy1),mul_nonneg (show 0≤(t:ℝ)^3 by positivity) hy0'.le]
  have hterm4 : Real.log (Real.log N)-Real.log (Real.log Y) ≤ Real.log (4*(t:ℝ)^3) := by
    rw [←Real.log_div hlogN0.ne' hlogY0.ne']
    apply Real.log_le_log (div_pos hlogN0 hlogY0)
    calc
      _ ≤ (((L:ℝ)+1)*Real.log 2)/Real.log Y := div_le_div_of_nonneg_right (dyad_log_bounds hN0).2.le hlogY0.le
      _ = ((L:ℝ)+1)/y := by rw [hlogY]; field_simp [hy0'.ne',hlog2.ne']
      _ ≤ _ := (div_le_iff₀ hy0').mpr hdivfloor
  have hm := roughMoment_le hz Y N (by linarith : z≤(Y:ℝ))
  have hp := roughPrimes_moment_bound rs hz Y N hY hYN (by linarith : 2*z≤(Y:ℝ))
  have htotal := hp.trans (mul_le_mul_of_nonneg_left (add_le_add hterm4 hterm3) (by positivity : 0≤2*z))
  change roughMoment z Y N ≤ roughMomentCoefficient z t * roughMassCutoff z Y N
  rw [mul_comm]
  exact hm.trans (mul_le_mul_of_nonneg_left htotal (roughMass_nonneg hz Y N))

theorem dyadic_rank_budget (L t k : ℕ) (ht : 0<t) (hk : k≤t^2) :
    ((2:ℕ)^(L/t^3))^k ≤ 2^(L/t) := by
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le ht).mpr
  calc
    (L/t^3)*k*t ≤ (L/t^3)*t^2*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
    _ = (L/t^3)*t^3 := by ring
    _ ≤ L := Nat.div_mul_le_self _ _

theorem roughMass_one_le {z : ℝ} (hz : 0≤z) (Y N : ℕ) (hN : 1≤N) :
    1 ≤ roughMassCutoff z Y N := by
  classical
  have h1 : 1∈roughSetCutoff Y N := (mem_roughSetCutoff Y N 1).mpr ⟨by decide,hN,fun p hp hd =>
    False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩
  have hsub : ({1}:Finset ℕ)⊆roughSetCutoff Y N := singleton_subset_iff.mpr h1
  have h := sum_le_sum_of_subset_of_nonneg hsub (f:=weight z) fun b _ _ => weight_nonneg hz b
  simpa [roughMassCutoff,weight,Omega] using h

noncomputable def roughGoodSetCutoff (Y M H : ℕ) : Finset ℕ := (roughSetCutoff Y M).filter fun b => Omega b≤H

noncomputable def roughGoodMass (z : ℝ) (Y M H : ℕ) : ℝ := ∑ b ∈ roughGoodSetCutoff Y M H,weight z b

theorem roughGoodMass_le {z : ℝ} (hz : 0≤z) (Y M N H : ℕ) (hMN : M≤N) :
    roughGoodMass z Y M H ≤ roughMassCutoff z Y N := by
  unfold roughGoodMass roughMassCutoff
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (roughSet_mono hMN)) fun b _ _ => weight_nonneg hz b

theorem roughGoodMass_high {z : ℝ} (hz : 0≤z) (Y M N H : ℕ) (hMN : M≤N) :
    roughMassCutoff z Y M - roughGoodMass z Y M H ≤ roughMoment z Y N / ((H:ℝ)+1) := by
  classical
  let S := (roughSetCutoff Y M).filter fun b => ¬ Omega b≤H
  have hsub : S⊆roughSetCutoff Y N := (filter_subset _ _).trans (roughSet_mono hMN)
  have hsplit := sum_filter_add_sum_filter_not (s:=roughSetCutoff Y M) (p:=(fun b => Omega b≤H)) (weight z)
  have he : roughMassCutoff z Y M - roughGoodMass z Y M H = ∑ b ∈ S,weight z b := by
    unfold roughMassCutoff roughGoodMass roughGoodSetCutoff
    linarith only [hsplit]
  rw [he]
  apply (le_div_iff₀ (by positivity : 0<(H:ℝ)+1)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ b ∈ S,(Omega b:ℝ)*weight z b := by
      apply sum_le_sum
      intro b hb
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg hz b)
      exact_mod_cast (show H+1≤Omega b by have := (mem_filter.mp hb).2; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => mul_nonneg (by positivity) (weight_nonneg hz b)

theorem dyadic_roughGoodMass_bound (rs : RosserSchoenfeldBounds) {z : ℝ} (hz : 0≤z)
    (hz' : z≤5/2) (N t K j H : ℕ) (ht : 10≤t) (hL : t^4≤dyad N)
    (hK : 0<K) (hKt : K≤t) (hj : j≤2*(dyad N/t)) :
    roughMassCutoff z (2^(dyad N/t^3)) N - roughGoodMass z (2^(dyad N/t^3)) (N/2^j) H ≤
      (shellErrorBound t K + roughMomentCoefficient z t/((H:ℝ)+1))*roughMassCutoff z (2^(dyad N/t^3)) N := by
  let Y : ℕ := 2^(dyad N/t^3)
  let M : ℕ := N/2^j
  have hS := dyadic_roughShell_bound rs hz hz' N t K j ht hL hK hKt hj
  have hM := dyadic_roughMoment_bound rs hz hz' N t ht hL
  have hG := roughGoodMass_high hz Y M N H (Nat.div_le_self _ _)
  have hD := div_le_div_of_nonneg_right hM (show 0≤(H:ℝ)+1 by positivity)
  change roughMassCutoff z Y N - roughGoodMass z Y M H ≤ _
  change roughMassCutoff z Y N - roughMassCutoff z Y M ≤ _ at hS
  change roughMoment z Y N ≤ _ at hM
  have he : (roughMomentCoefficient z t * roughMassCutoff z Y N)/((H:ℝ)+1) =
      (roughMomentCoefficient z t/((H:ℝ)+1))*roughMassCutoff z Y N := by ring
  change roughMoment z Y N/((H:ℝ)+1) ≤ _ at hD
  rw [he] at hD
  rw [add_mul]
  linarith only [hS,hG,hD]

end
end Kucheriaviy
