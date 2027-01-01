module
public import problems.kucheriaviy_log_density.lean.OddProductApprox
public import problems.kucheriaviy_log_density.lean.PrimeSelection
public import problems.kucheriaviy_log_density.lean.GeometricCutoffBridge
public import problems.kucheriaviy_log_density.lean.GeometricTruncation
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset Filter WeightedSperner
open scoped Topology

def dyadCutY (N t : ℕ) : ℕ := 2^(dyad N/t^3)
def dyadCutJ (N t : ℕ) : ℕ := dyad N/t

theorem dyadCutY_ge_two {N t : ℕ} (ht : 1≤t) (hL : t^4≤dyad N) :
    2≤dyadCutY N t := by
  have ht3 : 0<t^3 := by positivity
  have h : t≤dyad N/t^3 := (Nat.le_div_iff_mul_le ht3).2 (by simpa [pow_succ',mul_comm] using hL)
  exact (show 2≤(2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (ht.trans h))

theorem dyadCutJ_pos {N t : ℕ} (ht : 1≤t) (hL : t^4≤dyad N) : 0<dyadCutJ N t := by
  have ht0 : 0<t := by omega
  have h : t≤dyad N := (le_self_pow₀ ht (by decide : 4≠0)).trans hL
  exact Nat.div_pos h ht0

theorem dyad_cut_power {N t k : ℕ} (ht : 0<t) (hk : k≤t^2) :
    (dyadCutY N t)^k≤2^(dyadCutJ N t) := by
  unfold dyadCutY dyadCutJ
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le ht).2
  calc
    dyad N/t^3*k*t ≤ dyad N/t^3*t^2*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
    _ = dyad N/t^3*t^3 := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem oddPrimeRatio_lt_one {z : ℝ} (hz : 0≤z) (hz2 : z≤5/2) (Y : ℕ)
    (i : Fin (oddPrimeCount Y)) : 0≤selectedRatio z (oddPrimeAt Y) i ∧ selectedRatio z (oddPrimeAt Y) i<1 := by
  have hp : (3:ℝ)≤oddPrimeAt Y i := by
    exact_mod_cast (show 3≤oddPrimeAt Y i from (oddPrimeAt_spec Y i).2.1)
  unfold selectedRatio
  exact ⟨div_nonneg hz (by linarith), (div_lt_iff₀ (by linarith : 0<(oddPrimeAt Y i:ℝ))).2 (by linarith)⟩

theorem oddPrime_log_mean_le (rs : RosserSchoenfeldBounds) {z : ℝ}
    (hz : 0≤z) (hz2 : z≤5/2) {Y : ℕ} (hY : 1<Y) :
    geometricMean (selectedRatio z (oddPrimeAt Y)) (fun i=>Real.log (oddPrimeAt Y i:ℝ)) ≤
      6*z*Real.log Y := by
  rw [selected_geometricMean_log (fun i=>(oddPrimeAt_spec Y i).1)]
  · rw [oddPrime_sum Y (fun p=>z/((p:ℝ)-z)*Real.log p)]
    exact oddPrime_logMoment_bound rs hz hz2 Y hY
  · intro i
    have h : (3:ℝ)≤oddPrimeAt Y i := by exact_mod_cast (show 3≤oddPrimeAt Y i from (oddPrimeAt_spec Y i).2.1)
    linarith

theorem oddPrimeCutoff_ratio_bounds (rs : RosserSchoenfeldBounds) {z : ℝ}
    (hz : 0≤z) (hz2 : z≤5/2) {N t : ℕ} (ht : 1≤t) (hL : t^4≤dyad N) :
    let Y := dyadCutY N t
    let j := dyadCutJ N t
    1-15/(t:ℝ)^2 ≤
      (∑ e∈selectedExponentCutoff (oddPrimeAt Y) (2^j),vectorWeight (selectedRatio z (oddPrimeAt Y)) e)/
        normalizer (selectedRatio z (oddPrimeAt Y)) ∧
      (∑ e∈selectedExponentCutoff (oddPrimeAt Y) (2^j),vectorWeight (selectedRatio z (oddPrimeAt Y)) e)/
        normalizer (selectedRatio z (oddPrimeAt Y))≤1 := by
  dsimp only
  let Y := dyadCutY N t
  let j := dyadCutJ N t
  let p := oddPrimeAt Y
  let q := selectedRatio z p
  let E := selectedExponentCutoff p (2^j)
  have hY : 1<Y := (show 1<2 by decide).trans_le (dyadCutY_ge_two ht hL)
  have hj : 0<j := dyadCutJ_pos ht hL
  have hx : 1<(2:ℕ)^j := one_lt_pow₀ (by decide) hj.ne'
  have hq0 : ∀ i,0≤q i := fun i=>(oddPrimeRatio_lt_one hz hz2 Y i).1
  have hq1 : ∀ i,q i<1 := fun i=>(oddPrimeRatio_lt_one hz hz2 Y i).2
  have hn := normalizer_pos q hq1
  have hm := oddPrime_log_mean_le rs hz hz2 hY
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogY : Real.log (Y:ℝ)=(dyad N/t^3:ℕ)*Real.log 2 := by
    unfold Y dyadCutY
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hlogX : Real.log ((2^j:ℕ):ℝ)=(j:ℝ)*Real.log 2 := by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hdiv : (dyad N/t^3)*t^2≤j := by
    apply (Nat.le_div_iff_mul_le (show 0<t by omega)).2
    rw [show (dyad N/t^3)*t^2*t=(dyad N/t^3)*t^3 by ring]
    exact Nat.div_mul_le_self _ _
  have hdiv' : ((dyad N/t^3:ℕ):ℝ)*(t:ℝ)^2 ≤ j := by exact_mod_cast hdiv
  have ht0 : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hj0 : 0<(j:ℝ) := by exact_mod_cast hj
  have hcoef : geometricMean q (fun i=>Real.log (p i:ℝ))/Real.log ((2^j:ℕ):ℝ) ≤ 15/(t:ℝ)^2 := by
    rw [hlogX]
    have h1 : geometricMean q (fun i=>Real.log (p i:ℝ))/((j:ℝ)*Real.log 2) ≤
        (6*z*((dyad N/t^3:ℕ):ℝ)*Real.log 2)/((j:ℝ)*Real.log 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hlogY] at hm
      simpa [mul_assoc] using hm
    refine h1.trans ?_
    have he : (6*z*((dyad N/t^3:ℕ):ℝ)*Real.log 2)/((j:ℝ)*Real.log 2)=
        6*z*((dyad N/t^3:ℕ):ℝ)/(j:ℝ) := by field_simp [hlog2.ne']
    rw [he]
    apply (div_le_div_iff₀ hj0 (sq_pos_of_pos ht0)).2
    have h2 := mul_le_mul_of_nonneg_left hdiv' (by positivity : 0≤6*z)
    have h3 := mul_le_mul_of_nonneg_right (show 6*z≤15 by linarith) hj0.le
    nlinarith
  constructor
  · have hh := selectedExponentCutoff_normalized_lower (fun i=>(oddPrimeAt_spec Y i).1) hz hq1 hx
    exact (sub_le_sub_left hcoef 1).trans hh
  · apply (div_le_iff₀ hn).2
    rw [one_mul]
    exact finite_exponent_mass_le_normalizer q hq0 hq1 E

theorem oddPrimeCutoff_ratio_one (z : ℕ→ℝ) (t : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N) :
    Tendsto (fun N=>let Y:=dyadCutY N (t N); let j:=dyadCutJ N (t N)
      (∑ e∈selectedExponentCutoff (oddPrimeAt Y) (2^j),vectorWeight (selectedRatio (z N) (oddPrimeAt Y)) e)/
        normalizer (selectedRatio (z N) (oddPrimeAt Y))) atTop (𝓝 1) := by
  have hInv : Tendsto (fun N=>(t N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hlow : Tendsto (fun N=>1-15/(t N:ℝ)^2) atTop (𝓝 1) := by
    have h : Tendsto (fun N=>(1:ℝ)-15*((t N:ℝ)⁻¹)^2) atTop (𝓝 (1-15*0^2)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (hInv.pow 2))
    simpa [div_eq_mul_inv,inv_pow] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [ht.eventually_ge_atTop (1:ℕ),hL] with N h h'
    exact (oddPrimeCutoff_ratio_bounds rs (hz N) (hz2 N) h h').1
  · filter_upwards [ht.eventually_ge_atTop (1:ℕ),hL] with N h h'
    exact (oddPrimeCutoff_ratio_bounds rs (hz N) (hz2 N) h h').2

theorem dyadic_odd_product_ratio (z : ℕ→ℝ) (t : ℕ→ℕ)
    (rs : RosserSchoenfeldBounds) (hz : ∀ N,0≤z N) (hz2 : ∀ N,z N≤5/2)
    (ht : Tendsto t atTop atTop) (hL : ∀ᶠ N in atTop,(t N)^4≤dyad N)
    (hR : Tendsto (fun N=>roughMassCutoff (z N) (dyadCutY N (t N)) (N/2^(2*dyadCutJ N (t N)))/
      roughMassCutoff (z N) (dyadCutY N (t N)) N) atTop (𝓝 1)) :
    Tendsto (fun N=>oddWeightSum (z N) (N/2^dyadCutJ N (t N))/
      (normalizer (selectedRatio (z N) (oddPrimeAt (dyadCutY N (t N))))*
        roughMassCutoff (z N) (dyadCutY N (t N)) N)) atTop (𝓝 1) := by
  let Y : ℕ→ℕ := fun N=>dyadCutY N (t N)
  let j : ℕ→ℕ := fun N=>dyadCutJ N (t N)
  let d : ℕ→ℕ := fun N=>oddPrimeCount (Y N)
  let p : ∀ N,Fin (d N)→ℕ := fun N=>oddPrimeAt (Y N)
  let B : ℕ→Finset ℕ := fun N=>roughOddSet (p N) (N/2^(2*j N))
  let E : ∀ N,Finset (Fin (d N)→ℕ) := fun N=>selectedExponentCutoff (p N) (2^j N)
  have hp : ∀ N i,(p N i).Prime := fun N i=>(oddPrimeAt_spec (Y N) i).1
  have hinj : ∀ N,Function.Injective (p N) := fun N=>oddPrimeAt_injective (Y N)
  have hodd : ∀ N i,Odd (p N i) := fun N i=>oddPrimeAt_odd (Y N) i
  have hple : ∀ N i,p N i≤Y N := fun N i=>(oddPrimeAt_spec (Y N) i).2.2
  have hcover : ∀ N (r:ℕ), r.Prime → Odd r → r≤Y N → ∃ i,p N i=r := fun N r=>oddPrimeAt_cover
  have hY2 : ∀ᶠ N in atTop,2≤Y N := by
    filter_upwards [ht.eventually_ge_atTop (1:ℕ),hL] with N h h'
    exact dyadCutY_ge_two h h'
  have hR' : Tendsto (fun N=>(∑ b∈B N,weight (z N) b)/roughOddMass (z N) (p N) N) atTop (𝓝 1) := by
    apply hR.congr'
    filter_upwards [hY2] with N hY
    change roughMassCutoff (z N) (Y N) (N/2^(2*j N))/roughMassCutoff (z N) (Y N) N =
      roughOddMass (z N) (p N) (N/2^(2*j N))/roughOddMass (z N) (p N) N
    rw [roughOddMass_eq_cutoff hY (hp N) (hodd N) (hple N) (hcover N),
      roughOddMass_eq_cutoff hY (hp N) (hodd N) (hple N) (hcover N)]
  have hE := oddPrimeCutoff_ratio_one z t rs hz hz2 ht hL
  have hcut : ∀ᶠ N in atTop,∀ b∈B N,∀ e∈E N,b*primeMonomial (p N) e≤N/2^j N := by
    filter_upwards [] with N
    intro b hb e he
    have hb' : b≤N/2^(2*j N) := (mem_Icc.mp (mem_roughSet.mp (mem_roughOddSet.mp hb).1).1).2
    have he' : primeMonomial (p N) e≤2^j N := (mem_selectedExponentCutoff (hp N)).1 he
    calc
      _ ≤ (N/2^(2*j N))*2^j N := Nat.mul_le_mul hb' he'
      _ = ((N/2^j N)/2^j N)*2^j N := by rw [Nat.div_div_eq_div_mul,←pow_add,two_mul]
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hmain := oddProduct_ratio_one d (fun N=>N/2^j N) p z B E hp hinj hodd hz
    (fun N i=>(oddPrimeRatio_lt_one (hz N) (hz2 N) (Y N) i).2)
    (Eventually.of_forall fun N=>Nat.div_le_self _ _)
    (fun N b hb=>(mem_roughSet.mp (mem_roughOddSet.mp hb).1).2)
    (fun N b hb=>(mem_roughOddSet.mp hb).2) hcut hR' hE
  apply hmain.congr'
  filter_upwards [hY2] with N hY
  change _ / (normalizer _ * roughOddMass (z N) (p N) N) =
    _ / (normalizer _ * roughMassCutoff (z N) (Y N) N)
  rw [roughOddMass_eq_cutoff hY (hp N) (hodd N) (hple N) (hcover N)]

end
end Kucheriaviy
