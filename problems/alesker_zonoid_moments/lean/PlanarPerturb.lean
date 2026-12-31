module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.SegmentContinuity
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace AleskerMoment
open scoped BigOperators Topology
open Finset Filter Polynomial
noncomputable section

def planePerp (e:Vec 2):Vec 2 := ![-e 1,e 0]
def planeDet (u v:Vec 2):ℝ := u 0*v 1-u 1*v 0

def perturbDirection {m:ℕ} (e:Vec 2) (i:Fin m):Vec 2 :=
  e+((i.val:ℕ):ℝ) • planePerp e

theorem plane_norm_sq_pos {e:Vec 2} (he:e≠0) : 0<e 0^2+e 1^2 := by
  have hh : e 0≠0 ∨ e 1≠0 := by
    by_contra! h
    apply he
    funext j
    fin_cases j <;> simp [h]
  rcases hh with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (e 1)]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (e 0)]

theorem perturb_projection {m:ℕ}(e:Vec 2)(i:Fin m):
    dotV e (perturbDirection e i)=e 0^2+e 1^2 := by
  simp [dotV,perturbDirection,planePerp,Fin.sum_univ_two,Pi.add_apply,smul_eq_mul]
  ring

theorem perturb_det {m:ℕ}(e:Vec 2)(i j:Fin m):
    planeDet (perturbDirection e i) (perturbDirection e j)=
      ((j.val:ℝ)-(i.val:ℝ))*(e 0^2+e 1^2) := by
  simp [planeDet,perturbDirection,planePerp,Pi.add_apply,smul_eq_mul]
  ring

def projectionPoly {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) (i:Fin m):ℝ[X] :=
  Polynomial.C (dotV e (U i))+Polynomial.C (dotV e (perturbDirection e i))*Polynomial.X

def minorPoly {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) (i j:Fin m):ℝ[X] :=
  Polynomial.C (planeDet (U i) (U j))+
  Polynomial.C (planeDet (perturbDirection e i) (U j)+planeDet (U i) (perturbDirection e j))*Polynomial.X+
  Polynomial.C (planeDet (perturbDirection e i) (perturbDirection e j))*Polynomial.X^2

theorem projectionPoly_ne {m:ℕ} {e:Vec 2}(he:e≠0)(U:Fin m→Vec 2)(i:Fin m):
    projectionPoly e U i≠0 := by
  intro h
  have H:=congrArg (fun p:ℝ[X]=>p.coeff 1) h
  simp only [projectionPoly,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X,Polynomial.coeff_zero] at H
  norm_num at H
  rw [perturb_projection] at H
  linarith [plane_norm_sq_pos he]

theorem minorPoly_ne {m:ℕ} {e:Vec 2}(he:e≠0)(U:Fin m→Vec 2){i j:Fin m}(hij:i≠j):
    minorPoly e U i j≠0 := by
  intro h
  have H:=congrArg (fun p:ℝ[X]=>p.coeff 2) h
  simp only [minorPoly,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at H
  norm_num at H
  rw [perturb_det] at H
  have hdiff : (j.val:ℝ)-(i.val:ℝ)≠0 := by
    intro heq
    have H':j.val=i.val:=by exact_mod_cast sub_eq_zero.mp heq
    exact hij (Fin.ext H'.symm)
  exact (mul_ne_zero hdiff (plane_norm_sq_pos he).ne') H

theorem projectionPoly_eval {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) (i:Fin m) (t:ℝ):
    (projectionPoly e U i).eval t=dotV e (U i+t•perturbDirection e i) := by
  simp [projectionPoly,dotV,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem minorPoly_eval {m:ℕ} (e:Vec 2) (U:Fin m→Vec 2) (i j:Fin m) (t:ℝ):
    (minorPoly e U i j).eval t=planeDet (U i+t•perturbDirection e i) (U j+t•perturbDirection e j) := by
  simp [minorPoly,planeDet,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Every planar generator family can be approximated by families with all
projections in a prescribed nonzero direction and all two-column minors
nonzero. A one-parameter polynomial perturbation excludes only finitely many
parameter values. -/
theorem generic_planar_approx {m:ℕ} {e:Vec 2}(he:e≠0)(U:Fin m→Vec 2):
    ∃ V:ℕ→Fin m→Vec 2,
      (∀ n i,dotV e (V n i)≠0) ∧
      (∀ n i j,i≠j→planeDet (V n i) (V n j)≠0) ∧
      ∀ i,Tendsto (fun n=>V n i) atTop (𝓝 (U i)) := by
  let E : Set ℝ :=
    (⋃ i : Fin m,{t | IsRoot (projectionPoly e U i) t}) ∪
      (⋃ i : Fin m,⋃ j : Fin m, if i=j then ∅ else {t | IsRoot (minorPoly e U i j) t})
  have hE:E.Finite := by
    unfold E
    apply Set.Finite.union
    · apply Set.finite_iUnion
      intro i
      exact Polynomial.finite_setOfPred_isRoot (projectionPoly_ne he U i)
    · apply Set.finite_iUnion
      intro i
      apply Set.finite_iUnion
      intro j
      split
      · exact Set.finite_empty
      · rename_i hne
        exact Polynomial.finite_setOfPred_isRoot (minorPoly_ne he U hne)
  have hseq : ∀ n:ℕ,∃ t:ℝ,t∈Set.Ioo 0 (1/((n:ℝ)+1)) \ E := by
    intro n
    have hpos : (0:ℝ)<1/((n:ℝ)+1):=by positivity
    exact (Set.Ioo_infinite hpos).sdiff hE |>.nonempty
  choose t ht using hseq
  have ht0:Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>(ht n).1.1.le) (fun n=>(ht n).1.2.le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n i=>U i+t n•perturbDirection e i,?_ ,?_ ,?_⟩
  · intro n i h
    have H:IsRoot (projectionPoly e U i) (t n) := by
      unfold IsRoot
      rw [projectionPoly_eval,h]
    exact (ht n).2 (Or.inl (Set.mem_iUnion.mpr ⟨i,H⟩))
  · intro n i j hne h
    have H:IsRoot (minorPoly e U i j) (t n) := by
      unfold IsRoot
      rw [minorPoly_eval,h]
    have J : t n ∈ (if i=j then ∅ else {t | IsRoot (minorPoly e U i j) t}) := by simpa [hne] using H
    exact (ht n).2 (Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,J⟩⟩))
  · intro i
    simpa using (tendsto_const_nhds.add (ht0.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ=>perturbDirection e i) atTop (𝓝 (perturbDirection e i)))))

end
#print axioms generic_planar_approx
end AleskerMoment
