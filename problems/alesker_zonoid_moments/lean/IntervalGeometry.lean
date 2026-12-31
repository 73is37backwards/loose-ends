module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
@[expose] public section
open scoped BigOperators Topology
open Finset Filter MeasureTheory MvPolynomial
namespace AleskerMoment
noncomputable section

def symmetricInterval (r:ℝ):Set (Vec 1) := {x | -r≤x 0∧x 0≤r}

theorem centered_segment_interval (v:Vec 1):
    centeredSegment v=symmetricInterval |v 0|:=by
  ext x
  constructor
  · rintro ⟨t,ht,ht',rfl⟩
    change -|v 0|≤t*v 0∧t*v 0≤|v 0|
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨ht,ht'⟩)
  · intro hx
    by_cases h:v 0=0
    · have h0:x 0=0:=by
        change -|v 0|≤x 0∧x 0≤|v 0| at hx
        rw [h,abs_zero,neg_zero] at hx
        linarith [hx.1,hx.2]
      refine ⟨0,by norm_num,by norm_num,?_⟩
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i
      simpa using h0
    · let t:=x 0/v 0
      have ht:|t|≤1:=by
        dsimp [t]
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr h)).mpr (abs_le.mpr hx)
      refine ⟨t,(abs_le.mp ht).1,(abs_le.mp ht).2,?_⟩
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i
      change x 0=t*v 0
      dsimp [t]
      rw [div_mul_cancel₀ _ h]

theorem weighted_sum_intervals {m:ℕ}(a lam:Fin m→ℝ)
    (ha:∀i,0≤a i)(hlam:∀i,0≤lam i):
    weightedSum (fun i=>symmetricInterval (a i)) lam =
      symmetricInterval (∑i,a i*lam i):=by
  classical
  ext x
  let T:=∑i,a i*lam i
  have hT:0≤T:=sum_nonneg (fun i _=>mul_nonneg (ha i) (hlam i))
  constructor
  · rintro ⟨z,hz,rfl⟩
    change -T≤(∑i,lam i • z i) 0 ∧ (∑i,lam i • z i) 0≤T
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · unfold T
      rw [←sum_neg_distrib]
      exact sum_le_sum (fun i _=>by
        have H:=mul_le_mul_of_nonneg_left (hz i).1 (hlam i)
        linarith only [H,show lam i*(-a i)=-(a i*lam i) by ring])
    · unfold T
      exact sum_le_sum (fun i _=>by
        have H:=mul_le_mul_of_nonneg_left (hz i).2 (hlam i)
        simpa [mul_comm] using H)
  · intro hx
    change -T≤x 0∧x 0≤T at hx
    by_cases h:T=0
    · have hx0:x 0=0:=by rw [h,neg_zero] at hx;linarith [hx.1,hx.2]
      refine ⟨fun _=>0,fun i=>⟨by change -a i ≤ 0; linarith [ha i],ha i⟩,?_⟩
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i
      simpa using hx0
    · have hT0:0<T:=lt_of_le_of_ne hT (Ne.symm h)
      let z:Fin m→Vec 1:=fun i _=>x 0/T*a i
      have hr:|x 0/T|≤1:=by
        rw [abs_div,abs_of_pos hT0]
        exact (div_le_one hT0).mpr (abs_le.mpr hx)
      refine ⟨z,?_ ,?_⟩
      · intro i
        change -(a i)≤x 0/T*a i∧x 0/T*a i≤a i
        apply abs_le.mp
        rw [abs_mul,abs_of_nonneg (ha i)]
        exact mul_le_of_le_one_left (ha i) hr
      · funext i
        have hi:i=0:=Subsingleton.elim _ _
        subst i
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z]
        calc
          x 0=(x 0/T)*T:=by field_simp [h]
          _=∑j,lam j*(x 0/T*a j):=by
            unfold T
            rw [mul_sum]
            apply sum_congr rfl
            intro j hj
            ring

theorem one_dim_zonotope_interval {K:Set (Vec 1)}(hK:CenteredZonotope K):
    ∃ r:ℝ,0≤r∧K=symmetricInterval r:=by
  obtain ⟨m,u,hu⟩:=hK
  refine ⟨∑i,|u i 0|,sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  rw [hu]
  simp_rw [centered_segment_interval]
  simpa using weighted_sum_intervals (fun i=>|u i 0|) (fun _=>1)
    (fun i=>abs_nonneg _) (fun _=>zero_le_one)

theorem symmetric_interval_zonoid {r:ℝ}(hr:0≤r):CenteredZonoid (symmetricInterval r):=by
  have h:centeredSegment (fun _ : Fin 1=>r)=symmetricInterval r:=by
    rw [centered_segment_interval]
    simp [abs_of_nonneg hr]
  rw [←h]
  exact centeredSegment_zonoid _

/-- The actual Lebesgue integral of |x|^(2q) over a symmetric interval
in the one-coordinate product space. -/
theorem symmetric_interval_integral (r:ℝ)(hr:0≤r)(q:ℕ):
    (∫ x in symmetricInterval r,radialWeight q x) =
      (2/(2*(q:ℝ)+1))*r^(2*q+1):=by
  classical
  let e:=MeasurableEquiv.piUnique (fun _ : Fin 1=>ℝ)
  have he:MeasurePreserving e volume volume:=volume_preserving_piUnique _
  have hab : (fun x:Vec 1=>Set.indicator (Set.Icc (-r) r) (fun y:ℝ=>y^(2*q)) (e x)) =
      Set.indicator (symmetricInterval r) (radialWeight q):=by
    funext x
    have hex:e x=x 0:=by
      change x default=x 0
      congr
    rw [hex,Set.indicator_apply,Set.indicator_apply]
    have hmem:x 0∈Set.Icc (-r) r ↔ x∈symmetricInterval r:=Iff.rfl
    by_cases h : x ∈ symmetricInterval r
    · simp [h, hmem.mpr h,radialWeight,pow_mul]
    · simp [h, show x 0 ∉ Set.Icc (-r) r from fun hh => h (hmem.mp hh)]
  have hsym:MeasurableSet (symmetricInterval r):=by
    change MeasurableSet ((fun x:Vec 1=>x 0) ⁻¹' Set.Icc (-r) r)
    exact measurableSet_Icc.preimage (measurable_pi_apply _)
  rw [←integral_indicator hsym,←hab,he.integral_comp',integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -r≤r),integral_pow]
  push_cast
  have hp:(-r)^(2*q+1) = -(r^(2*q+1)):=by
    simp only [pow_succ (-r) (2*q), pow_mul (-r) 2 q, neg_sq]
    rw [pow_succ r (2*q), pow_mul r 2 q]
    ring
  rw [hp]
  ring

theorem moment_of_interval_family {m:ℕ}(a:Fin m→ℝ)(ha:∀i,0≤a i)(q:ℕ):
    MomentPoly (fun i=>symmetricInterval (a i)) (radialWeight q) (intervalMomentPoly a q):=by
  intro lam hlam
  rw [weighted_sum_intervals a lam ha hlam,eval_interval_moment,
    symmetric_interval_integral _ (sum_nonneg (fun i _=>mul_nonneg (ha i) (hlam i))) q]

theorem one_dim_zonotope_positive {m q:ℕ}(K:Fin m→Set (Vec 1))
    (hK:∀i,CenteredZonotope (K i))(P:MvPolynomial (Fin m) ℝ)
    (hP:MomentPoly K (radialWeight q) P):CoeffPositive P:=by
  classical
  choose a ha hshape using fun i=>one_dim_zonotope_interval (hK i)
  have hK':K=fun i=>symmetricInterval (a i):=funext hshape
  have he:P=intervalMomentPoly a q:=polynomial_ext_nonnegative (by
    intro x hx
    rw [hP x hx,hK',←moment_of_interval_family a ha q x hx])
  rw [he]
  exact interval_moment_positive a ha q

theorem one_dim_universal_positive (hcont:PublishedMomentContinuity)(q:ℕ):
    UniversalPositive 1 q:=by
  classical
  intro m K P hK hP
  choose Z hZ hlim using fun i=>(hK i).2.2
  choose a ha hshape using fun (n:ℕ) (i:Fin m)=>one_dim_zonotope_interval (hZ i n)
  let Kn:ℕ→Fin m→Set (Vec 1):=fun n i=>Z i n
  let Pn:ℕ→MvPolynomial (Fin m) ℝ:=fun n=>intervalMomentPoly (a n) q
  have hz:∀n i,CenteredZonoid (Kn n i):=by
    intro n i
    change CenteredZonoid (Z i n)
    rw [hshape n i]
    exact symmetric_interval_zonoid (ha n i)
  have hPn:∀n,MomentPoly (Kn n) (radialWeight q) (Pn n):=by
    intro n
    have H:Kn n=fun i=>symmetricInterval (a n i):=funext (hshape n)
    rw [H]
    exact moment_of_interval_family (a n) (ha n) q
  have hw:(fun x:Vec 1=>eval x (radialPolynomial 1 q))=radialWeight q:=by
    funext x
    simp [radialPolynomial,radialWeight]
  intro ν
  have hlimν := hcont 1 m K Kn (radialPolynomial 1 q) P Pn hK hz hlim
    (by rwa [hw]) (by rwa [hw]) ν
  exact ge_of_tendsto' hlimν (fun n => show 0 ≤ (Pn n).coeff ν from interval_moment_positive (a n) (ha n) q ν)

#print axioms symmetric_interval_integral
#print axioms one_dim_universal_positive

end
end AleskerMoment
