module

public import problems.steinerberger_distance_variance.lean.BetaKernel
public import problems.steinerberger_distance_variance.lean.HighDimBeta
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.KernelLower
open Set MeasureTheory intervalIntegral
open scoped ENNReal
open HighDimBeta

def g (q z : ℝ) := Real.sqrt (1+q^2-2*q*z)
def evenG (q z : ℝ) := (g q z+g q (-z))/2
def w (j : ℕ) (z : ℝ) := (Real.sqrt (1-z^2))^j

theorem g5_exact {q : ℝ} (hq : 0≤q) (hq1 : q≤1) :
    (∫ z, g q z ∂weightedLaw 2) = 1+2*q^2/5-q^4/35 := by
  rw [density_integral]
  have hK : K 2 0=4/3 := by
    unfold K
    have H : Set.EqOn (fun z : ℝ ↦ z^(2*0)*(Real.sqrt (1-z^2))^2) (fun z ↦ 1-z^2) (uIcc (-1) 1) := by
      intro z hz
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hz
      have hh := abs_le.mpr hz
      simp only [Nat.mul_zero,pow_zero,one_mul]
      exact Real.sq_sqrt (by nlinarith [sq_le_sq' hz.1 hz.2] : 0≤1-z^2)
    rw [intervalIntegral.integral_congr H,intervalIntegral.integral_sub
      (intervalIntegrable_const) ((show Continuous (fun z : ℝ ↦ z^2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_pow]; norm_num
  rw [hK]
  by_cases hq0 : q=0
  · subst q
    have H : (∫ z in (-1:ℝ)..1, g 0 z * (Real.sqrt (1-z^2))^2)=K 2 0 := by simp [K,g]
    rw [H,hK]; norm_num
  have hqp : 0<q := lt_of_le_of_ne hq (Ne.symm hq0)
  let A := 1+q^2
  let B := 2*q
  let L : ℝ→ℝ := fun z ↦ A-B*z
  let F : ℝ→ℝ := fun z ↦ -((1-A^2/B^2)*(2/3:ℝ)*(L z)^((3:ℝ)/2) +
      (2*A/B^2)*(2/5:ℝ)*(L z)^((5:ℝ)/2) -
      (1/B^2)*(2/7:ℝ)*(L z)^((7:ℝ)/2))/B
  have hB : B≠0 := by dsimp [B]; positivity
  have dL (z : ℝ) : HasDerivAt L (-B) z := by
    convert (hasDerivAt_const z A).sub ((hasDerivAt_id z).const_mul B) using 1 <;> simp [L]
    rfl
  have Fderiv (z : ℝ) (hz : z∈uIcc (-1:ℝ) 1) : HasDerivAt F (g q z*(1-z^2)) z := by
    have H3 := (Real.hasDerivAt_rpow_const (x:=L z) (p:=(3:ℝ)/2) (Or.inr (by norm_num))).comp z (dL z)
    have H5 := (Real.hasDerivAt_rpow_const (x:=L z) (p:=(5:ℝ)/2) (Or.inr (by norm_num))).comp z (dL z)
    have H7 := (Real.hasDerivAt_rpow_const (x:=L z) (p:=(7:ℝ)/2) (Or.inr (by norm_num))).comp z (dL z)
    have HH := (((H3.const_mul ((1-A^2/B^2)*(2/3:ℝ))).add (H5.const_mul ((2*A/B^2)*(2/5:ℝ)))).sub
      (H7.const_mul ((1/B^2)*(2/7:ℝ)))).neg.div_const B
    change HasDerivAt F _ z at HH
    convert HH using 1
    have hL : 0≤L z := by
      rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hz
      dsimp [L,A,B]; nlinarith [mul_nonneg hq (sub_nonneg.mpr hz.2),sq_nonneg (1-q)]
    have H (k : ℕ) : (L z)^((1/2:ℝ)+(k:ℝ)) = Real.sqrt (L z)*(L z)^k := by
      rw [Real.rpow_add' hL (by positivity : (1/2:ℝ)+(k:ℝ)≠0),Real.rpow_natCast,← Real.sqrt_eq_rpow]
    rw [show (3:ℝ)/2-1=1/2 by norm_num,show (5:ℝ)/2-1=1/2+↑(1:ℕ) by norm_num,
      show (7:ℝ)/2-1=1/2+↑(2:ℕ) by norm_num,H 1,H 2,← Real.sqrt_eq_rpow]
    change g q z*(1-z^2)=_
    unfold g
    have hL' : 1+q^2-2*q*z = L z := by rfl
    rw [hL']
    dsimp [L]
    field_simp [hB]; ring
  have bEq : Set.EqOn (fun z : ℝ ↦ g q z*(Real.sqrt (1-z^2))^2) (fun z ↦ g q z*(1-z^2)) (uIcc (-1) 1) := by
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hz
    have H := sq_le_sq' hz.1 hz.2
    change g q z*(Real.sqrt (1-z^2))^2 = g q z*(1-z^2)
    rw [Real.sq_sqrt (by linarith : 0≤1-z^2)]
  rw [intervalIntegral.integral_congr bEq,intervalIntegral.integral_eq_sub_of_hasDerivAt Fderiv
    ((show Continuous (fun z ↦ g q z*(1-z^2)) by unfold g; fun_prop).intervalIntegrable _ _)]
  have L1 : L 1=(1-q)^2 := by dsimp [L,A,B]; ring
  have Lm : L (-1)=(1+q)^2 := by dsimp [L,A,B]; ring
  have pow_odd (x : ℝ) (hx : 0≤x) (k : ℕ) : (x^2)^((k:ℝ)/2)=x^k := by
    rw [show (k:ℝ)/2=(1/2:ℝ)*(k:ℝ) by ring,Real.rpow_mul_natCast (sq_nonneg _),← Real.sqrt_eq_rpow,Real.sqrt_sq hx]
  dsimp only [F]
  rw [L1,Lm,
    show (3:ℝ)/2=(↑(3:ℕ):ℝ)/2 by norm_num,
    show (5:ℝ)/2=(↑(5:ℕ):ℝ)/2 by norm_num,
    show (7:ℝ)/2=(↑(7:ℕ):ℝ)/2 by norm_num,
    pow_odd _ (sub_nonneg.mpr hq1) 3,pow_odd _ (sub_nonneg.mpr hq1) 5,pow_odd _ (sub_nonneg.mpr hq1) 7,
    pow_odd _ (by positivity) 3,pow_odd _ (by positivity) 5,pow_odd _ (by positivity) 7]
  dsimp [A,B]
  field_simp [hq0]; ring


theorem beta_even (q : ℝ) (m : ℕ) :
    (∫ z, g q z ∂weightedLaw m) = ∫ z, evenG q z ∂weightedLaw m := by
  rw [density_integral,density_integral]
  congr 1
  let f : ℝ→ℝ := fun z ↦ g q z*w m z
  have H := intervalIntegral.integral_comp_neg (f:=f) (a:=(-1:ℝ)) (b:=1)
  simp only [neg_neg] at H
  have he : (fun z : ℝ ↦ evenG q z*(Real.sqrt (1-z^2))^m) = fun z ↦ (f z+f (-z))/2 := by
    funext z; simp [f,evenG,w]; ring
  change (∫ z in (-1:ℝ)..1,f z)=_
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_add
    ((show Continuous f by unfold f g w; fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun z => f (-z)) by unfold f g w; fun_prop).intervalIntegrable _ _),H]
  ring

lemma evenG_nonneg (q z : ℝ) : 0≤evenG q z :=
  div_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)

lemma evenG_sq {q z : ℝ} (hz : |z|≤1) :
    evenG q z ^2 = (1+q^2+Real.sqrt ((1+q^2)^2-(2*q*z)^2))/2 := by
  have H : |2*q*z| ≤ 1+q^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H := mul_le_mul_of_nonneg_left hz (show 0≤2*|q| by positivity)
    nlinarith [sq_abs q,sq_nonneg (|q|-1)]
  have Hb := abs_le.mp H
  have h1 : 0≤1+q^2-2*q*z := by linarith [Hb.2]
  have h2 : 0≤1+q^2-2*q*(-z) := by linarith [Hb.1]
  have Hprod : g q z*g q (-z)= Real.sqrt ((1+q^2)^2-(2*q*z)^2) := by
    unfold g
    rw [← Real.sqrt_mul h1]; congr 1; ring
  unfold evenG
  have h3 := Real.sq_sqrt h1
  have h4 := Real.sq_sqrt h2
  change g q z^2=1+q^2-2*q*z at h3
  change g q (-z)^2=1+q^2-2*q*(-z) at h4
  nlinarith

lemma evenG_anti (q : ℝ) {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) (hxy : |x|≤|y|) :
    evenG q y≤evenG q x := by
  apply (sq_le_sq₀ (evenG_nonneg q y) (evenG_nonneg q x)).mp
  rw [evenG_sq hy,evenG_sq hx]
  have hs : x^2≤y^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxy 2
  have H : (2*q*x)^2 ≤ (2*q*y)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg (2*q)) (sub_nonneg.mpr hs)]
  linarith [Real.sqrt_le_sqrt (sub_le_sub_left H ((1+q^2)^2))]

lemma w_anti (j : ℕ) {x y : ℝ} (hxy : |x|≤|y|) : w j y≤w j x := by
  have hs : x^2≤y^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxy 2
  unfold w
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (sub_le_sub_left hs _)) _

lemma w_nonneg (j : ℕ) (z : ℝ) : 0≤w j z := pow_nonneg (Real.sqrt_nonneg _) _
lemma w_le_one (j : ℕ) (z : ℝ) : w j z≤1 :=
  pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith [sq_nonneg z])) 

lemma w_mul (j : ℕ) (z : ℝ) : w j z * w 2 z = w (j+2) z := by simp [w,pow_add]

lemma K0_eq (m : ℕ) : K m 0 = ∫ z in (-1:ℝ)..1,w m z := by simp [K,w]

/-- Monotone likelihood-ratio comparison. Relative to the dimension-five angular density,
the higher dimensional density has an extra factor decreasing in the absolute cosine,
as does the symmetrized distance function. -/
theorem beta_kernel_ge_five (q : ℝ) (m : ℕ) (hm : 2≤m) :
    (∫ z, g q z ∂weightedLaw 2) ≤ ∫ z, g q z ∂weightedLaw m := by
  by_cases h : m=2
  · simp [h]
  let j := m-2
  have hj : 0<j := by dsimp [j]; omega
  have hJM : j+2=m := by dsimp [j]; omega
  have hwM (z : ℝ) : w j z * w 2 z = w m z := by rw [w_mul,hJM]
  let c := K m 0/K 2 0
  have hKm := K_pos m
  have hK2 := K_pos 2
  have hc0 : 0<c := div_pos hKm hK2
  have hc1 : c≤1 := by
    apply (div_le_one hK2).mpr
    rw [K0_eq,K0_eq]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((show Continuous (w m) by unfold w; fun_prop).intervalIntegrable _ _)
      ((show Continuous (w 2) by unfold w; fun_prop).intervalIntegrable _ _)
    intro z _
    rw [← hwM]
    exact mul_le_of_le_one_left (w_nonneg 2 z) (w_le_one j z)
  have hc : c ∈ Icc (w j 1) (w j 0) := by simpa [w,hj.ne'] using (show c∈Icc (0:ℝ) 1 from ⟨hc0.le,hc1⟩)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1)
    (show ContinuousOn (w j) (Icc 0 1) from (show Continuous (w j) by unfold w; fun_prop).continuousOn) hc
  let p := evenG q
  let k := p u
  have H (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : 0≤(p z-k)*(w j z-c)*w 2 z := by
    have hz' := abs_le.mpr hz
    have hu'': |u|≤1 := by rw [abs_of_nonneg hu.1]; exact hu.2
    have Hc : w j u=c := hu'
    by_cases hxy : |z|≤|u|
    · have hp := evenG_anti q hz' hu'' hxy
      have hw := w_anti j hxy
      rw [Hc] at hw
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hw)) (w_nonneg _ _)
    · have hp := evenG_anti q hu'' hz' (le_of_not_ge hxy)
      have hw := w_anti j (le_of_not_ge hxy)
      rw [Hc] at hw
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) (sub_nonpos.mpr hw)) (w_nonneg _ _)
  have H0 := intervalIntegral.integral_nonneg (μ:=volume) (by norm_num : (-1:ℝ)≤1) H
  have heq : (fun z ↦ (p z-k)*(w j z-c)*w 2 z) =
      fun z ↦ (p z*w m z-c*(p z*w 2 z)) - k*(w m z-c*w 2 z) := by
    funext z; rw [← hwM]; ring
  rw [heq] at H0
  have cp : Continuous p := by unfold p evenG g; fun_prop
  have cw (l : ℕ) : Continuous (w l) := by unfold w; fun_prop
  have I (f : ℝ→ℝ) (hf : Continuous f) : IntervalIntegrable f volume (-1) 1 := hf.intervalIntegrable _ _
  have i1 := I (fun z ↦ p z*w m z) (cp.mul (cw m))
  have i2 := I (fun z ↦ c*(p z*w 2 z)) (continuous_const.mul (cp.mul (cw 2)))
  have i3 := I (fun z ↦ w m z) (cw m)
  have i4 := I (fun z ↦ c*w 2 z) (continuous_const.mul (cw 2))
  have i5 := I (fun z ↦ k*(w m z-c*w 2 z)) (continuous_const.mul ((cw m).sub (continuous_const.mul (cw 2))))
  rw [intervalIntegral.integral_sub (i1.sub i2) i5,intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub i3 i4,
    intervalIntegral.integral_const_mul,← K0_eq,← K0_eq] at H0
  have hcEq : K m 0-c*K 2 0=0 := by dsimp [c]; field_simp [hK2.ne']; ring
  rw [hcEq,mul_zero,sub_zero] at H0
  rw [beta_even q 2,beta_even q m,density_integral,density_integral]
  change ((∫ z in (-1:ℝ)..1,p z*w 2 z)/K 2 0)≤((∫ z in (-1:ℝ)..1,p z*w m z)/K m 0)
  rw [div_le_div_iff₀ hK2 hKm]
  have H1 := sub_nonneg.mp H0
  dsimp [c] at H1
  rw [div_mul_eq_mul_div] at H1
  exact (div_le_iff₀ hK2).mp (by simpa [mul_comm (K m 0)] using H1)

theorem beta_kernel_lower (q : ℝ) (m : ℕ) (hm : 2≤m) (hq : 0≤q) (hq1 : q≤1) :
    1+2*q^2/5-q^4/35 ≤ ∫ z,g q z ∂weightedLaw m := by
  rw [← g5_exact hq hq1]
  exact beta_kernel_ge_five q m hm

#print axioms g5_exact
#print axioms beta_kernel_lower


section Geometry
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

theorem actual_kernel_lower (m : ℕ) (hm : 2≤m) (hd : Module.finrank ℝ E=m+3)
    (e:E) (he:‖e‖=1) {r s : ℝ} (hr : 0<r) (hs : 0≤s) (hrs : s≤r) :
    r*(1+2*(s/r)^2/5-(s/r)^4/35) ≤
      sphericalDistanceKernel (s • e) (r^2)/(volume : Measure E).toSphere.real univ := by
  rw [normalized_kernel_beta m hd e he r s hr.le hs]
  have h := beta_kernel_lower (s/r) m hm (div_nonneg hs hr.le) ((div_le_one hr).mpr hrs)
  apply (mul_le_mul_of_nonneg_left h hr.le).trans_eq
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [g]
  nth_rw 1 [← Real.sqrt_sq hr.le]
  rw [← Real.sqrt_mul (sq_nonneg r)]
  congr 1; field_simp [hr.ne']

theorem actual_kernel_lower_unit (m : ℕ) (hm : 2≤m) (hd : Module.finrank ℝ E=m+3)
    (e:E) (he:‖e‖=1) (q : ℝ) (hq : 0≤q) (hq1 : q≤1) :
    1+2*q^2/5-q^4/35 ≤
      sphericalDistanceKernel (q • e) 1/(volume : Measure E).toSphere.real univ := by
  simpa using actual_kernel_lower m hm hd e he (r:=1) (s:=q) zero_lt_one hq hq1

end Geometry
#print axioms actual_kernel_lower
#print axioms actual_kernel_lower_unit

end DistanceVariance.KernelLower
