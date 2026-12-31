module
public import problems.alesker_zonoid_moments.lean.FacetFirstVariation
public import problems.alesker_zonoid_moments.lean.LPFullMixed
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Calculus.TangentCone.Real
@[expose] public section

namespace AleskerMoment.General
open scoped BigOperators
open MvPolynomial Finset Finsupp MeasureTheory
noncomputable section

/-- Two polynomials agreeing on all strictly positive tuples are equal. -/
theorem polynomial_ext_positive {ι:Type*} {P Q:MvPolynomial ι ℝ}
    (h:∀ x:ι→ℝ,(∀i,0<x i)→eval x P=eval x Q):P=Q:=by
  apply MvPolynomial.funext_set (fun _=>Set.Ioi (0:ℝ))
    (fun _=>Set.Ioi_infinite _)
  intro x hx
  exact h x (fun i=>hx i (Set.mem_univ _))

/-- The coefficient of the weight of the possibly nonzonoid body. -/
def firstWeightCoeff (R:MvPolynomial (Fin 6) ℝ):MvPolynomial (Fin 5) ℝ :=
  (finSuccEquiv ℝ 5 R).coeff 1

theorem firstWeightCoeff_deriv (R:MvPolynomial (Fin 6) ℝ) (lam:Fin 5→ℝ):
    HasDerivWithinAt (fun s:ℝ=>eval (Fin.cons s lam) R)
      (eval lam (firstWeightCoeff R)) (Set.Ici 0) 0:=by
  let p:Polynomial ℝ:=Polynomial.map (eval lam) (finSuccEquiv ℝ 5 R)
  have heval:(fun s:ℝ=>eval (Fin.cons s lam) R)=(fun s=>p.eval s):=
    funext (fun s=>eval_eq_eval_mv_eval' lam s R)
  rw [heval]
  have h:=p.hasDerivWithinAt 0 (Set.Ici 0)
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at h
  norm_num at h
  change HasDerivWithinAt (fun s=>p.eval s) (p.coeff 1) (Set.Ici 0) 0 at h
  have hc:p.coeff 1=eval lam (firstWeightCoeff R):=by
    unfold p firstWeightCoeff
    rw [coeff_eval_eq_eval_coeff]
  rwa [hc] at h

theorem firstWeightCoeff_eval_facetVariation (hFV:PublishedFacetFirstVariation)
    (U:Fin 5→Vec 4)(K:Set (Vec 4))(hU:GenericFourDim U)(hK:CenteredConvex K)
    (R:MvPolynomial (Fin 6) ℝ)(hR:MomentPoly (family K U) (radialWeight 1) R)
    (lam:Fin 5→ℝ)(hlam:∀i,0<lam i):
    eval lam (firstWeightCoeff R)=facetVariation U K lam:=by
  have h1:=firstWeightCoeff_deriv R lam
  have h2:HasDerivWithinAt
      (fun s:ℝ=>∫ x in weightedSum (family K U) (Fin.cons s lam),radialWeight 1 x)
      (eval lam (firstWeightCoeff R)) (Set.Ici 0) 0:=by
    apply h1.congr_of_mem _ (Set.mem_Ici.mpr le_rfl)
    intro s hs
    exact (hR (Fin.cons s lam) (fun i=>Fin.cases (Set.mem_Ici.mp hs) (fun j=>(hlam j).le) i)).symm
  have h3:=hFV U K lam hU hK hlam
  exact (h2.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h3.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem firstWeightCoeff_squarefree (R:MvPolynomial (Fin 6) ℝ):
    (firstWeightCoeff R).coeff (squarefreeIndex univ)=R.coeff (squarefreeIndex univ):=by
  rw [firstWeightCoeff,finSuccEquiv_coeff_coeff]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

def facetBasisSet (f:Fin 10):Finset (Fin 5):=univ.image (basis f)
def facetOmitSet (f:Fin 10):Finset (Fin 5):=univ.image (omitIdx f)

theorem facetBasisSet_card (f:Fin 10):(facetBasisSet f).card=3:=by
  revert f
  decide

theorem facet_complement (f:Fin 10):univ\facetBasisSet f=facetOmitSet f:=by
  revert f
  decide

theorem facet_complement_card (f:Fin 10):(univ\facetBasisSet f).card=2:=by
  revert f
  decide

theorem facet_basis_mem (f:Fin 10)(j:Fin 3):basis f j∈facetBasisSet f:=by
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem facet_omit_not_mem (f:Fin 10)(j:Fin 2):omitIdx f j∉facetBasisSet f:=by
  intro h
  obtain ⟨i,_,hi⟩:=mem_image.mp h
  exact basis_omit_disjoint f i j hi

theorem facet_basis_prod (f:Fin 10)(lam:Fin 5→ℝ):
    (∏ i∈facetBasisSet f,lam i)=∏ j:Fin 3,lam (basis f j):=by
  unfold facetBasisSet
  exact prod_image (fun _ _ _ _ h=>basis_injective f h)

theorem facet_complement_prod (f:Fin 10)(a:Fin 5→ℝ):
    (∏ i∈univ\facetBasisSet f,a i)=∏ j:Fin 2,a (omitIdx f j):=by
  rw [facet_complement]
  unfold facetOmitSet
  exact prod_image (fun _ _ _ _ h=>omit_injective f h)

def facetScalar (U:Fin 5→Vec 4)(f:Fin 10)(z:Vec 3)(i:Fin 5):ℝ:=
  if i∈facetBasisSet f then z (Function.invFun (basis f) i)
  else realSign (dotV (facetNormal U f) (U i))

theorem facetScalar_basis (U:Fin 5→Vec 4)(f:Fin 10)(z:Vec 3)(j:Fin 3):
    facetScalar U f z (basis f j)=z j:=by
  simp [facetScalar,facet_basis_mem,Function.leftInverse_invFun (basis_injective f) j]

theorem facetScalar_omit (U:Fin 5→Vec 4)(f:Fin 10)(z:Vec 3)(j:Fin 2):
    facetScalar U f z (omitIdx f j)=realSign (dotV (facetNormal U f) (U (omitIdx f j))):=by
  simp [facetScalar,facet_omit_not_mem]

def facetCoordCoeff (U:Fin 5→Vec 4)(f:Fin 10)(k:Fin 4)(z:Vec 3)(i:Fin 5):ℝ:=
  facetScalar U f z i * U i k

theorem facetCoordCoeff_continuous (U:Fin 5→Vec 4)(f:Fin 10)(k:Fin 4)(i:Fin 5):
    Continuous (fun z=>facetCoordCoeff U f k z i):=by
  unfold facetCoordCoeff facetScalar
  by_cases h:i∈facetBasisSet f
  · simp only [ite_eq_left h]
    exact (continuous_apply _).mul continuous_const
  · simp only [ite_eq_right h]
    exact continuous_const

theorem facetCoord_eval (U:Fin 5→Vec 4)(f:Fin 10)(k:Fin 4)(z:Vec 3)(lam:Fin 5→ℝ):
    eval lam (linearForm (facetCoordCoeff U f k z))=facetPoint U f lam z k:=by
  classical
  rw [eval_linear_form,←Finset.sum_sdiff (Finset.subset_univ (facetBasisSet f)),facet_complement]
  unfold facetBasisSet facetOmitSet
  rw [sum_image (fun _ _ _ _ h=>omit_injective f h),
    sum_image (fun _ _ _ _ h=>basis_injective f h)]
  simp only [facetCoordCoeff,facetScalar_omit,facetScalar_basis,facetPoint,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  · apply sum_congr rfl
    intro i hi
    ring
  · apply sum_congr rfl
    intro i hi
    ring

def facetTilePoly (U:Fin 5→Vec 4)(K:Set (Vec 4))(f:Fin 10)(k:Fin 4)(z:Vec 3):
    MvPolynomial (Fin 5) ℝ:=
  monomial (squarefreeIndex (facetBasisSet f)) (2*supportValue K (facetNormal U f)) *
    (linearForm (facetCoordCoeff U f k z))^((univ\facetBasisSet f).card)

theorem facetTilePoly_support (U:Fin 5→Vec 4)(K:Set (Vec 4))(f:Fin 10)(k:Fin 4)(z:Vec 3):
    (facetTilePoly U K f k z).support ⊆ boundedExponents (Fin 5) 5:=by
  apply support_subset_boundedExponents
  simpa [facetTilePoly] using tile_degree (facetBasisSet f) (facetCoordCoeff U f k z) (2*supportValue K (facetNormal U f))

def facetTileIntegral (U:Fin 5→Vec 4)(K:Set (Vec 4))(f:Fin 10)(k:Fin 4):
    MvPolynomial (Fin 5) ℝ:=
  polynomialAverage (volume.restrict (unitCube 3)) (boundedExponents (Fin 5) 5)
    (facetTilePoly U K f k)

theorem facetTileIntegral_eval (U:Fin 5→Vec 4)(K:Set (Vec 4))(f:Fin 10)(k:Fin 4)(lam:Fin 5→ℝ):
    eval lam (facetTileIntegral U K f k)=2*supportValue K (facetNormal U f) *
      (∏ j:Fin 3,lam (basis f j)) *(∫ z in unitCube 3,(facetPoint U f lam z k)^2):=by
  classical
  unfold facetTileIntegral
  rw [eval_polynomial_average _ _ _ (facetTilePoly_support U K f k) (by
      intro r hr
      apply ContinuousOn.integrableOn_compact
      · rw [unitCube_eq_Icc]; exact isCompact_Icc
      · exact (tile_coeff_continuous (facetBasisSet f) (facetCoordCoeff U f k)
          (2*supportValue K (facetNormal U f)) (facetCoordCoeff_continuous U f k) r).continuousOn)]
  simp only [facetTilePoly,map_mul,map_pow,eval_monomial,squarefreeIndex_prod,
    facetCoord_eval,facet_complement_card,facet_basis_prod]
  rw [integral_const_mul]

theorem facetPoint_coord_continuous (U:Fin 5→Vec 4)(f:Fin 10)(lam:Fin 5→ℝ)(k:Fin 4):
    Continuous (fun z=>facetPoint U f lam z k):=by
  unfold facetPoint
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact continuous_const.add (continuous_finsetSum _ (fun j _=>
    ((continuous_apply j).mul continuous_const).mul continuous_const))

def facetVariationPoly (U:Fin 5→Vec 4)(K:Set (Vec 4)):MvPolynomial (Fin 5) ℝ:=
  ∑ f:Fin 10,∑ k:Fin 4,facetTileIntegral U K f k

theorem facetVariationPoly_eval (U:Fin 5→Vec 4)(K:Set (Vec 4))(lam:Fin 5→ℝ):
    eval lam (facetVariationPoly U K)=facetVariation U K lam:=by
  classical
  unfold facetVariationPoly facetVariation
  simp only [map_sum,facetTileIntegral_eval]
  apply sum_congr rfl
  intro f hf
  have hInt:∀ k∈(univ:Finset (Fin 4)), Integrable
      (fun z:Vec 3 => (facetPoint U f lam z k)^2) (volume.restrict (unitCube 3)):=by
    intro k hk
    exact ((facetPoint_coord_continuous U f lam k).pow 2).continuousOn.integrableOn_compact
      (by rw [unitCube_eq_Icc]; exact isCompact_Icc)
  rw [←Finset.mul_sum,←integral_finsetSum univ hInt]
  simp [radialWeight]

set_option maxRecDepth 10000 in
theorem facetTileIntegral_coeff (U:Fin 5→Vec 4)(K:Set (Vec 4))(f:Fin 10)(k:Fin 4):
    (facetTileIntegral U K f k).coeff (squarefreeIndex univ)=
      32*supportValue K (facetNormal U f) *
      (∏ j:Fin 2,realSign (dotV (facetNormal U f) (U (omitIdx f j)))*U (omitIdx f j) k):=by
  classical
  unfold facetTileIntegral
  rw [polynomialAverage_coeff_exact _ _ _ _ (facetTilePoly_support U K f k)]
  unfold facetTilePoly
  rw [tile_fullmixed_integrated (volume.restrict (unitCube 3)) (facetBasisSet f)
    (facetCoordCoeff U f k) (fun i=>realSign (dotV (facetNormal U f) (U i))*U i k) _ (by
      intro z i hi
      simp [facetCoordCoeff,facetScalar,hi])]
  rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    ←Measure.real_def,unitCube_real_volume,facet_complement_card,facet_complement_prod]
  norm_num; ring

/-- Exact signed facet support sum. -/
def facetSignedSupport (U:Fin 5→Vec 4)(K:Set (Vec 4)):ℝ:=
  ∑ f:Fin 10, supportValue K (facetNormal U f) *
    realSign (dotV (facetNormal U f) (U (omitIdx f 0))) *
    realSign (dotV (facetNormal U f) (U (omitIdx f 1))) *
    dotV (U (omitIdx f 0)) (U (omitIdx f 1))

theorem facetVariationPoly_coeff (U:Fin 5→Vec 4)(K:Set (Vec 4)):
    (facetVariationPoly U K).coeff (squarefreeIndex univ)=32*facetSignedSupport U K:=by
  classical
  simp only [facetVariationPoly,facetSignedSupport,coeff_sum,facetTileIntegral_coeff,Finset.mul_sum]
  apply sum_congr rfl
  intro f hf
  unfold dotV
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [Fin.prod_univ_two]
  ring

/-- Formal transfer from actual weighted first variation to the full mixed
coefficient, using only the explicitly cited analytic/geometric input. -/
theorem actual_facet_coefficient (hFV:PublishedFacetFirstVariation)
    (U:Fin 5→Vec 4)(K:Set (Vec 4))(hU:GenericFourDim U)(hK:CenteredConvex K)
    (R:MvPolynomial (Fin 6) ℝ)(hR:MomentPoly (family K U) (radialWeight 1) R):
    R.coeff (squarefreeIndex univ)=32*facetSignedSupport U K:=by
  have h:firstWeightCoeff R=facetVariationPoly U K:=by
    apply polynomial_ext_positive
    intro lam hlam
    rw [firstWeightCoeff_eval_facetVariation hFV U K hU hK R hR lam hlam,
      facetVariationPoly_eval]
  rw [←firstWeightCoeff_squarefree R,h,facetVariationPoly_coeff]

#print axioms actual_facet_coefficient
end
end AleskerMoment.General
