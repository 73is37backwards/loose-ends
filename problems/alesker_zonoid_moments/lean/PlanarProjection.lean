module
public import problems.alesker_zonoid_moments.lean.PlanarLP
@[expose] public section
open Finset
open scoped BigOperators
namespace AleskerMoment
noncomputable section

def perpDirection (e:Vec 2) : Vec 2 := fun j=>if j=0 then -e 1 else e 0

def dirNormSq (e:Vec 2) : ℝ := e 0^2+e 1^2

def projSlope {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) (i:Fin m) : ℝ :=
  dotV (perpDirection e) (U i)/dotV e (U i)

def projEta {m:ℕ} (e:Vec 2) (s:Fin m→ℝ) (I:Finset (Fin m)) : Vec 2 :=
  if h:I.card=2 then
    fun k=> (-s (I.orderIsoOfFin h 0).val*s (I.orderIsoOfFin h 1).val)*e k +
      (s (I.orderIsoOfFin h 0).val+s (I.orderIsoOfFin h 1).val)*perpDirection e k
  else 0

theorem dirNormSq_pos {e:Vec 2} (he:e≠0) : 0<dirNormSq e := by
  unfold dirNormSq
  by_contra! h
  have h0:e 0=0:=by nlinarith [sq_nonneg (e 1)]
  have h1:e 1=0:=by nlinarith [sq_nonneg (e 0)]
  apply he
  funext j
  fin_cases j <;> assumption

theorem slope_mul_proj {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) {i:Fin m}
    (hi:dotV e (U i)≠0) :
    dotV e (U i)*projSlope e U i=dotV (perpDirection e) (U i) := by
  unfold projSlope
  field_simp

theorem proj_basis_det_mul {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) {I:Finset (Fin m)} (h:I.card=2) :
    basisDet U I*dirNormSq e =
      dotV e (U (I.orderIsoOfFin h 0).val)*dotV e (U (I.orderIsoOfFin h 1).val)*
        (projSlope e U (I.orderIsoOfFin h 1).val-projSlope e U (I.orderIsoOfFin h 0).val) := by
  let a:Fin m:=(I.orderIsoOfFin h 0).val
  let b:Fin m:=(I.orderIsoOfFin h 1).val
  have Ha:=slope_mul_proj e U (ht a)
  have Hb:=slope_mul_proj e U (ht b)
  rw [basisDet,dite_eq_left h]
  change Matrix.det (Matrix.of (fun i j:Fin 2=> U (I.orderIsoOfFin h j).val i))*dirNormSq e=_
  rw [Matrix.det_fin_two,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply]
  change ((U a) 0*(U b) 1-(U b) 0*(U a) 1)*dirNormSq e =
    dotV e (U a)*dotV e (U b)*(projSlope e U b-projSlope e U a)
  calc
    _=dotV e (U a)*dotV (perpDirection e) (U b)-dotV e (U b)*dotV (perpDirection e) (U a):=by
      simp [dirNormSq,dotV,Fin.sum_univ_two,perpDirection]; ring
    _=_:=by rw [←Ha,←Hb]; ring

theorem proj_basis_det_abs {m:ℕ} {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U))
    {I:Finset (Fin m)} (h:I.card=2) :
    |basisDet U I| =
      |basisDet (planarU (fun i=>|dotV e (U i)|) (projSlope e U)) I|/dirNormSq e := by
  have hn:=dirNormSq_pos he
  have H:=congrArg abs (proj_basis_det_mul e U ht h)
  rw [abs_mul,abs_of_pos hn,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr (hs (planar_pair_order I h)))] at H
  rw [planar_basis_det _ _ h,abs_of_pos (mul_pos (mul_pos (abs_pos.mpr (ht _)) (abs_pos.mpr (ht _))) (sub_pos.mpr (hs (planar_pair_order I h))))]
  exact (eq_div_iff hn.ne').mpr H

theorem proj_lp_bases {m:ℕ} {e:Vec 2} (_he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U)) :
    lpBases U=(univ:Finset (Fin m)).powersetCard 2 := by
  ext I
  simp only [lpBases,mem_filter,mem_powersetCard,subset_univ,true_and]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    have H:=proj_basis_det_mul e U ht h
    intro hz
    rw [hz,zero_mul] at H
    exact (mul_ne_zero (mul_ne_zero (ht _) (ht _)) (sub_pos.mpr (hs (planar_pair_order I h))).ne') H.symm

theorem proj_dual_residual {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) {I:Finset (Fin m)} (h:I.card=2) (j:Fin m) :
    dualResidual U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) I j =
      dotV e (U j)*(projSlope e U j-projSlope e U (I.orderIsoOfFin h 0).val)*
        (projSlope e U j-projSlope e U (I.orderIsoOfFin h 1).val) := by
  let s:=projSlope e U
  let a:Fin m:=(I.orderIsoOfFin h 0).val
  let b:Fin m:=(I.orderIsoOfFin h 1).val
  have H : dotV (projEta e s I) (U j)=(-s a*s b)*dotV e (U j)+(s a+s b)*dotV (perpDirection e) (U j):=by
    unfold projEta
    rw [dite_eq_left h]
    simp [dotV,Fin.sum_univ_two,a,b]
    ring
  unfold dualResidual
  change dotV e (U j)*(s j)^2-dotV (projEta e s I) (U j)=_
  rw [H,←slope_mul_proj e U (ht j)]
  change dotV e (U j)*(s j)^2-(-s a*s b*dotV e (U j)+(s a+s b)*(dotV e (U j)*s j))=
    dotV e (U j)*(s j-s a)*(s j-s b)
  ring

theorem proj_generic_lp {m:ℕ} {e:Vec 2} (he:e≠0) (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U)) :
    genericLPHeights U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) := by
  intro I hI
  rw [proj_lp_bases he U ht hs] at hI
  have h:= (mem_powersetCard.mp hI).2
  have hpair:=planar_pair_eq I h
  constructor
  · intro i hi
    have H:=proj_dual_residual e U ht h i
    rw [hpair] at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with he'|he'
    · rw [he',sub_self,mul_zero,zero_mul] at H
      unfold dualResidual at H
      rw [he']
      exact (sub_eq_zero.mp H).symm
    · rw [he',sub_self,mul_zero] at H
      unfold dualResidual at H
      rw [he']
      exact (sub_eq_zero.mp H).symm
  · intro j hj
    have hn0:j≠(I.orderIsoOfFin h 0).val:=fun he'=>hj (by rw [he']; exact Subtype.property _)
    have hn1:j≠(I.orderIsoOfFin h 1).val:=fun he'=>hj (by rw [he']; exact Subtype.property _)
    rw [proj_dual_residual e U ht h]
    exact mul_ne_zero (mul_ne_zero (ht j) (sub_ne_zero.mpr (fun he'=>hn0 (hs.injective he'))))
      (sub_ne_zero.mpr (fun he'=>hn1 (hs.injective he')))

theorem signed_proj_factor {t z:ℝ} (ht:t≠0) (hz:z≠0) :
    realSign (t*z)*t=realSign z*|t| := by
  rcases lt_or_gt_of_ne ht with htn|htp <;> rcases lt_or_gt_of_ne hz with hzn|hzp
  · rw [realSign,ite_eq_right (mul_pos_of_neg_of_neg htn hzn).not_gt,ite_eq_right (mul_ne_zero ht hz),
      realSign,ite_eq_left hzn,abs_of_neg htn]
    ring
  · rw [realSign,ite_eq_left (mul_neg_of_neg_of_pos htn hzp),realSign,ite_eq_right hzp.not_gt,
      ite_eq_right hz,abs_of_neg htn]
    ring
  · rw [realSign,ite_eq_left (mul_neg_of_pos_of_neg htp hzn),realSign,ite_eq_left hzn,abs_of_pos htp]
  · rw [realSign,ite_eq_right (mul_pos htp hzp).not_gt,ite_eq_right (mul_ne_zero ht hz),
      realSign,ite_eq_right hzp.not_gt,ite_eq_right hz,abs_of_pos htp]

theorem proj_factor_eq {m:ℕ} {e:Vec 2} (U:Fin m→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U))
    {I:Finset (Fin m)} (h:I.card=2) {j:Fin m} (hj:j∉I) :
    realSign (dualResidual U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) I j)*
      dotV e (U j) =
    realSign (dualResidual (planarU (fun i=>|dotV e (U i)|) (projSlope e U))
      (fun i=>|dotV e (U i)| *(projSlope e U i)^2) (planarEta (projSlope e U)) I j)*
      dotV firstDirection (planarU (fun i=>|dotV e (U i)|) (projSlope e U) j) := by
  let s:=projSlope e U
  let a:Fin m:=(I.orderIsoOfFin h 0).val
  let b:Fin m:=(I.orderIsoOfFin h 1).val
  have hja:j≠a:=fun he=>hj (by rw [he]; exact Subtype.property _)
  have hjb:j≠b:=fun he=>hj (by rw [he]; exact Subtype.property _)
  have hZ:(s j-s a)*(s j-s b)≠0:=
    mul_ne_zero (sub_ne_zero.mpr (fun h=>hja (hs.injective h))) (sub_ne_zero.mpr (fun h=>hjb (hs.injective h)))
  rw [proj_dual_residual e U ht h j,planar_dual_residual _ _ h j,planar_first_dot]
  rw [mul_assoc,mul_assoc,signed_proj_factor (ht j) hZ,signed_proj_factor (abs_pos.mpr (ht j)).ne' hZ,abs_abs]

theorem proj_lp_sum_nonneg (r:ℕ) {e:Vec 2} (he:e≠0) (U:Fin (2*r)→Vec 2)
    (ht:∀ i,dotV e (U i)≠0) (hs:StrictMono (projSlope e U)) :
    0≤∑ I∈lpBases U, |basisDet U I| *
      (∏ k∈univ\I,realSign (dualResidual U (fun i=>dotV e (U i)*(projSlope e U i)^2) (projEta e (projSlope e U)) I k)*
        dotV e (U k)) := by
  let x:=fun i=>|dotV e (U i)|
  let s:=projSlope e U
  have hx:∀i,0<x i:=fun i=>abs_pos.mpr (ht i)
  have H:=planar_lp_sum_nonneg r hx hs
  rw [planar_lp_bases hx hs] at H
  rw [proj_lp_bases he U ht hs]
  have hsum:
    (∑ I∈(univ:Finset (Fin (2*r))).powersetCard 2, |basisDet U I| *
      (∏ k∈univ\I,realSign (dualResidual U (fun i=>dotV e (U i)*s i^2) (projEta e s) I k)*dotV e (U k))) =
    (∑ I∈(univ:Finset (Fin (2*r))).powersetCard 2, |basisDet (planarU x s) I| *
      (∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*s i^2) (planarEta s) I k)*dotV firstDirection (planarU x s k)))/dirNormSq e := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro I hI
    have h:I.card=2:=(mem_powersetCard.mp hI).2
    rw [proj_basis_det_abs he U ht hs h]
    have hprod: (∏ k∈univ\I,realSign (dualResidual U (fun i=>dotV e (U i)*s i^2) (projEta e s) I k)*dotV e (U k)) =
        ∏ k∈univ\I,realSign (dualResidual (planarU x s) (fun i=>x i*s i^2) (planarEta s) I k)*dotV firstDirection (planarU x s k):=
      prod_congr rfl fun k hk=>proj_factor_eq U ht hs h (mem_sdiff.mp hk).2
    rw [hprod]
    ring
  change 0≤_
  rw [hsum]
  exact div_nonneg H (dirNormSq_pos he).le

#print axioms proj_lp_sum_nonneg
#print axioms proj_generic_lp
end
end AleskerMoment
