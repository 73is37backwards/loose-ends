module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.BasisCertificate
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open Finset MvPolynomial
namespace AleskerMoment.GenericWitness
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

noncomputable section

def U (i : Fin 7) : Vec 3 := ![1,(a i:ℝ),(b i:ℝ)]
def W (i : Fin 7) : ℝ := (w i:ℝ)
def e1 : Vec 3 := ![1,0,0]

theorem basisIndex_lt (I : Finset (Fin 7)) (h : I.card=3) {k l : Fin 3} (hkl:k<l) :
    basisIndex I h k < basisIndex I h l :=
  (I.orderEmbOfFin h).strictMono hkl

theorem basisIndex_mem (I : Finset (Fin 7)) (h : I.card=3) (k : Fin 3) :
    basisIndex I h k∈I := (I.orderIsoOfFin h k).property

theorem mem_basisIndex (I : Finset (Fin 7)) (h : I.card=3) {j : Fin 7} (hj:j∈I) :
    j=basisIndex I h 0 ∨ j=basisIndex I h 1 ∨ j=basisIndex I h 2 := by
  obtain ⟨k,hk⟩ := (I.orderIsoOfFin h).surjective ⟨j,hj⟩
  have he : basisIndex I h k=j := congrArg Subtype.val hk
  fin_cases k <;> simp_all

theorem basisDet_U (I : Finset (Fin 7)) (h : I.card=3) :
    basisDet U I = (det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2):ℝ) := by
  rw [basisDet,dite_eq_left h]
  change Matrix.det (Matrix.of (fun i j : Fin 3 => U (basisIndex I h j) i)) = _
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply,U,det]
  ring

theorem all_basis_nonzero :
    ∀ I∈(univ : Finset (Fin 7)).powersetCard 3, basisDet U I≠0 := by
  intro I hI
  have h : I.card=3 := (Finset.mem_powersetCard.mp hI).2
  rw [basisDet_U I h]
  exact_mod_cast exact_generic_minors (basisIndex I h 0) (basisIndex I h 1)
    (basisIndex I h 2) (basisIndex_lt I h (by decide))
    (basisIndex_lt I h (by decide))

theorem U_lpBases_eq : lpBases U=(univ : Finset (Fin 7)).powersetCard 3 := by
  ext I
  simp only [lpBases,Finset.mem_filter]
  exact ⟨And.left,fun h=>⟨h,all_basis_nonzero I h⟩⟩

theorem U_lpBases_nonempty : (lpBases U).Nonempty := by
  rw [U_lpBases_eq]
  exact ⟨{0,1,2},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩⟩

def cross (x y : Vec 3) : Vec 3 :=
  ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]

def tripleEta (i j k : Fin 7) : Vec 3 :=
  ((w i:ℝ)/(det i j k:ℝ)) • cross (U j) (U k)+
  ((w j:ℝ)/(det i j k:ℝ)) • cross (U k) (U i)+
  ((w k:ℝ)/(det i j k:ℝ)) • cross (U i) (U j)

def eta (I : Finset (Fin 7)) : Vec 3 :=
  if h : I.card=3 then tripleEta (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2)
  else 0

theorem dot_tripleEta (i j k l : Fin 7) :
    dotV (tripleEta i j k) (U l) =
      ((w i*det l j k+w j*det i l k+w k*det i j l:ℤ):ℝ)/(det i j k:ℝ) := by
  simp only [dotV,Fin.sum_univ_three,tripleEta,cross,U,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  norm_num [det]
  simp only [div_eq_mul_inv]
  ring

theorem det_repeat_left (i k : ℕ) : det i i k=0 := by unfold det; ring
theorem det_repeat_right (i j : ℕ) : det i j j=0 := by unfold det; ring
theorem det_repeat_ends (i j : ℕ) : det i j i=0 := by unfold det; ring

theorem dual_fits {I : Finset (Fin 7)} (h : I.card=3)
    (hd : det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2)≠0)
    {l : Fin 7} (hl:l∈I) : dotV (eta I) (U l)=W l := by
  simp only [eta,h,dite_true,W,dot_tripleEta]
  have hd' : ((det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2):ℤ):ℝ)≠0 := by
    exact_mod_cast hd
  rcases mem_basisIndex I h hl with h0|h1|h2
  · rw [h0]
    simp [det_repeat_left,det_repeat_ends,hd']
  · rw [h1]
    simp [det_repeat_left,det_repeat_right,hd']
  · rw [h2]
    simp [det_repeat_right,det_repeat_ends,hd']

theorem residual_formula {I : Finset (Fin 7)} (h : I.card=3)
    (hd : det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2)≠0)
    (l : Fin 7) :
    dualResidual U W eta I l =
      (resid (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2) l:ℝ) /
        (det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2):ℝ) := by
  simp only [dualResidual,W,eta,h,dite_true,dot_tripleEta,resid]
  push_cast
  have hd' : ((det (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2):ℤ):ℝ)≠0 := by
    exact_mod_cast hd
  field_simp [hd']
  ring

theorem U_generic_heights : genericLPHeights U W eta := by
  intro I hI
  rw [U_lpBases_eq] at hI
  have h : I.card=3 := (Finset.mem_powersetCard.mp hI).2
  have hij := basisIndex_lt I h (show (0:Fin 3)<1 by decide)
  have hjk := basisIndex_lt I h (show (1:Fin 3)<2 by decide)
  have hd := exact_generic_minors (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2) hij hjk
  refine ⟨fun i hi=>dual_fits h hd hi,?_⟩
  intro l hl
  have hr := exact_generic_residual (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2)
    l hij hjk (fun he=>hl (by rw [he]; exact basisIndex_mem I h 0))
    (fun he=>hl (by rw [he]; exact basisIndex_mem I h 1)) (fun he=>hl (by rw [he]; exact basisIndex_mem I h 2)) hd
  rw [residual_formula h hd]
  exact div_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hd)

theorem realSign_cast_div {r d : ℤ} (hd:d≠0) :
    realSign ((r:ℝ)/(d:ℝ))=(signI (r*d):ℝ) := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd
  have hsq : 0<(d:ℝ)*(d:ℝ) := mul_self_pos.mpr hd'
  have heq : (r:ℝ)/(d:ℝ)=((r*d:ℤ):ℝ)/((d:ℝ)*(d:ℝ)) := by
    push_cast
    field_simp
  rw [heq]
  rcases lt_trichotomy (r*d) 0 with h|h|h
  · have h' : (((r*d:ℤ):ℝ)/((d:ℝ)*(d:ℝ)))<0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast h) hsq
    rw [realSign,ite_eq_left h',signI,ite_eq_left h]
    norm_num
  · rw [realSign,signI,h]
    norm_num
  · have h' : 0<(((r*d:ℤ):ℝ)/((d:ℝ)*(d:ℝ))) :=
      div_pos (by exact_mod_cast h) hsq
    rw [realSign,ite_eq_right (not_lt.mpr h'.le),ite_eq_right (ne_of_gt h'),
      signI,ite_eq_right (not_lt.mpr h.le),ite_eq_right (ne_of_gt h)]
    norm_num

end

noncomputable section

theorem basis_term_cast (I : Finset (Fin 7)) (hI : I∈lpBases U) :
    |basisDet U I| *(∏ l∈(univ : Finset (Fin 7))\I,realSign (dualResidual U W eta I l)) =
      (intBasisTerm I:ℝ) := by
  rw [U_lpBases_eq] at hI
  have h : I.card=3 := (Finset.mem_powersetCard.mp hI).2
  have hd := exact_generic_minors (basisIndex I h 0) (basisIndex I h 1) (basisIndex I h 2)
    (basisIndex_lt I h (by decide)) (basisIndex_lt I h (by decide))
  rw [basisDet_U I h]
  simp only [intBasisTerm,h,dite_true,Int.cast_mul,Int.cast_prod,Nat.cast_natAbs]
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [residual_formula h hd,realSign_cast_div hd]

theorem actual_signed_basis_sum :
    (∑ I∈lpBases U, |basisDet U I| *
      ∏ l∈(univ : Finset (Fin 7))\I,realSign (dualResidual U W eta I l)) = -2 := by
  calc
    _ = ∑ I∈lpBases U, (intBasisTerm I:ℝ) := by
      apply Finset.sum_congr rfl
      intro I hI
      exact basis_term_cast I hI
    _ = ((∑ I∈(univ : Finset (Fin 7)).powersetCard 3,intBasisTerm I:ℤ):ℝ) := by
      rw [U_lpBases_eq,Int.cast_sum]
    _ = -2 := by rw [exact_powerset_sum]; norm_num

end

#print axioms all_basis_nonzero
#print axioms U_generic_heights
#print axioms actual_signed_basis_sum

end AleskerMoment.GenericWitness
