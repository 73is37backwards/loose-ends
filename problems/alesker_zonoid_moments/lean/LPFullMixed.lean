module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.TileIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
@[expose] public section
open scoped BigOperators
open Finset Finsupp MvPolynomial MeasureTheory
namespace AleskerMoment
noncomputable section

/-- The linear coefficient in each tile, separated into basis and nonbasis
variables. The nonbasis coefficient is independent of the cube parameter. -/
def tileScalar {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (z : Vec d) (j : Fin m) : ℝ :=
  if hj : j∈I then z ((I.orderIsoOfFin h).symm ⟨j,hj⟩)
  else realSign (dualResidual U w eta I j)

def tileDirectionalCoeff {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e z : Vec d) (j : Fin m) : ℝ := tileScalar U w eta I h z j * dotV e (U j)

theorem tileDirectionalCoeff_continuous {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e : Vec d) (j : Fin m) : Continuous (fun z => tileDirectionalCoeff U w eta I h e z j) := by
  unfold tileDirectionalCoeff tileScalar
  split
  · exact (continuous_apply _).mul continuous_const
  · exact continuous_const

theorem tilePoint_sum {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (lam : Fin m → ℝ) (z : Vec d) :
    tilePoint U w eta I lam z = ∑ j, (tileScalar U w eta I h z j*lam j) • U j := by
  classical
  unfold tilePoint
  rw [dite_eq_left h]
  rw [← Finset.sum_sdiff (Finset.subset_univ I)]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp [tileScalar, (Finset.mem_sdiff.mp hj).2]
  · rw [← Finset.sum_attach I, ← Finset.univ_eq_attach]
    apply Fintype.sum_equiv (I.orderIsoOfFin h).toEquiv
    intro k
    change (z k * lam ((I.orderIsoOfFin h k).val)) • U ((I.orderIsoOfFin h k).val) =
      (tileScalar U w eta I h z ((I.orderIsoOfFin h k).val) * lam ((I.orderIsoOfFin h k).val)) • U ((I.orderIsoOfFin h k).val)
    rw [tileScalar, dite_eq_left (I.orderIsoOfFin h k).property]
    congr 2
    exact congrArg z ((I.orderIsoOfFin h).symm_apply_apply k).symm

def dotLinear {d : ℕ} (e : Vec d) : Vec d →ₗ[ℝ] ℝ where
  toFun := dotV e
  map_add' x y := by simp [dotV, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [dotV, Finset.mul_sum, mul_left_comm]

theorem tilePoint_dot {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e : Vec d) (lam : Fin m → ℝ) (z : Vec d) :
    dotV e (tilePoint U w eta I lam z) = eval lam (linearForm (tileDirectionalCoeff U w eta I h e z)) := by
  rw [tilePoint_sum U w eta I h, eval_linear_form]
  change dotLinear e (∑ j, (tileScalar U w eta I h z j*lam j) • U j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  change (tileScalar U w eta I h z j*lam j)*dotV e (U j) = _
  unfold tileDirectionalCoeff
  ring

theorem unitCube_eq_Icc (d : ℕ) : unitCube d = Set.Icc (fun _=>-1) (fun _=>1) := by
  ext z
  simp [unitCube, Set.mem_Icc, Pi.le_def, forall_and]

theorem unitCube_real_volume (d : ℕ) : (volume : Measure (Vec d)).real (unitCube d) = 2^d := by
  rw [unitCube_eq_Icc, Measure.real_def, Real.volume_Icc_pi_toReal (by intro j; norm_num)]
  norm_num

def tileDirPoly {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e z : Vec d) : MvPolynomial (Fin m) ℝ :=
  monomial (squarefreeIndex I) |basisDet U I| *
    (linearForm (tileDirectionalCoeff U w eta I h e z))^((univ\I).card)

def tileDirIntegral {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e : Vec d) : MvPolynomial (Fin m) ℝ :=
  polynomialAverage (volume.restrict (unitCube d)) (boundedExponents (Fin m) m)
    (tileDirPoly U w eta I h e)

theorem tileDirIntegral_coeff {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e : Vec d) : (tileDirIntegral U w eta I h e).coeff (squarefreeIndex univ) =
      (2^d:ℝ) * (|basisDet U I| * (((univ\I).card.factorial:ℝ)*
        ∏ j∈univ\I, (realSign (dualResidual U w eta I j)*dotV e (U j)))) := by
  classical
  unfold tileDirIntegral
  rw [polynomialAverage_coeff_exact _ _ _ _ (fun z =>
    support_subset_boundedExponents _ _ (by simpa [tileDirPoly] using tile_degree I (tileDirectionalCoeff U w eta I h e z) |basisDet U I|))]
  unfold tileDirPoly
  rw [tile_fullmixed_integrated (volume.restrict (unitCube d)) I
    (tileDirectionalCoeff U w eta I h e) (fun j=>realSign (dualResidual U w eta I j)*dotV e (U j)) _ (by
      intro z j hj
      simp [tileDirectionalCoeff,tileScalar,hj])]
  rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← Measure.real_def, unitCube_real_volume]

theorem tileDirIntegral_eval {d m : ℕ} (U : Fin m → Vec d) (w : Fin m → ℝ)
    (eta : Finset (Fin m) → Vec d) (I : Finset (Fin m)) (h : I.card=d)
    (e : Vec d) (lam : Fin m → ℝ) : eval lam (tileDirIntegral U w eta I h e) =
      |basisDet U I| * (∏ j∈I,lam j) *
        ∫ z in unitCube d, (dotV e (tilePoint U w eta I lam z))^((univ\I).card) := by
  classical
  unfold tileDirIntegral
  rw [eval_polynomial_average _ _ _ (fun z =>
    support_subset_boundedExponents _ _ (by simpa [tileDirPoly] using tile_degree I (tileDirectionalCoeff U w eta I h e z) |basisDet U I|)) (by
      intro r hr
      apply ContinuousOn.integrableOn_compact
      · rw [unitCube_eq_Icc]; exact isCompact_Icc
      · exact (tile_coeff_continuous I (tileDirectionalCoeff U w eta I h e) _
          (tileDirectionalCoeff_continuous U w eta I h e) r).continuousOn)]
  unfold tileDirPoly
  simp only [map_mul, map_pow, eval_monomial, squarefreeIndex_prod, ← tilePoint_dot U w eta I h]
  rw [integral_const_mul]

theorem lpBases_card {d m:ℕ} {U:Fin m→Vec d} {I:Finset (Fin m)} (hI:I∈lpBases U) : I.card=d := by
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2

/-- The actual directional moment's full mixed coefficient obtained from
Mao--Liu's LP tile formula. The degree condition is exactly m=d+2q. -/
theorem lp_fullmixed_directional {d m q:ℕ} (hm:m=d+2*q)
    (U:Fin m→Vec d) (w:Fin m→ℝ) (eta:Finset (Fin m)→Vec d) (e:Vec d)
    (hLP:PublishedLPTileFormula) (hfull:(lpBases U).Nonempty)
    (hAll:∀ I∈(univ : Finset (Fin m)).powersetCard d, basisDet U I≠0)
    (hgen:genericLPHeights U w eta)
    (P:MvPolynomial (Fin m) ℝ) (hP:MomentPoly (fun i=>centeredSegment (U i))
      (directionalWeight e q) P) :
    P.coeff (squarefreeIndex univ) = (2^d:ℝ)*(Nat.factorial (2*q):ℝ)*
      ∑ I∈lpBases U, |basisDet U I| * ∏ j∈univ\I,
        realSign (dualResidual U w eta I j)*dotV e (U j) := by
  classical
  let Q : MvPolynomial (Fin m) ℝ := ∑ I∈lpBases U,
    if h : I.card=d then tileDirIntegral U w eta I h e else 0
  have hcard : ∀ I∈lpBases U, (univ\I).card=2*q := by
    intro I hI
    have hi := lpBases_card hI
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hi]
    omega
  have hPQ : P=Q := polynomial_ext_nonnegative (by
    intro lam hlam
    rw [hP lam hlam]
    have hp := hLP d m U w eta (directionalPolynomial e q) lam hfull hAll hgen hlam
    have heval : ∀ x:Vec d, eval x (directionalPolynomial e q)=directionalWeight e q x := by
      intro x
      simp [directionalPolynomial, directionalWeight, eval_linear_form]
    simp_rw [heval] at hp
    rw [hp]
    unfold Q
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [dite_eq_left (lpBases_card hI), tileDirIntegral_eval, hcard I hI]
    rfl)
  rw [hPQ]
  unfold Q
  rw [coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [dite_eq_left (lpBases_card hI), tileDirIntegral_coeff, hcard I hI]
  ring

end
#print axioms tilePoint_dot
#print axioms tileDirIntegral_coeff
#print axioms tileDirIntegral_eval
#print axioms lp_fullmixed_directional
end AleskerMoment
