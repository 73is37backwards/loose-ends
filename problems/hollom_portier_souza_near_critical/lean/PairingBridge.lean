module
public import problems.hollom_portier_souza_near_critical.lean.ChordGeometry
public import problems.hollom_portier_souza_near_critical.lean.PairingSample
public import problems.hollom_portier_souza_near_critical.lean.LiCount
public import problems.hollom_portier_souza_near_critical.lean.LiPairingFull
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace RLONearCritical
open Finset RLOCount RLOCollision
open scoped BigOperators Classical
noncomputable section

/-- The anchor and two indexed signs in every pair are the same sign cube
as one Boolean at each individual vector. -/
def pairSignEquiv (m:ℕ):(Option (Fin m×Bool)→Bool)≃PairSigns m where
  toFun s := ((fun i=>s (some (i,false)), fun i=>s (some (i,true))), s none)
  invFun p := fun
    | none => p.2
    | some (i,b) => if b then p.1.2 i else p.1.1 i
  left_inv s := by
    funext j
    cases j with
    | none => rfl
    | some j => rcases j with ⟨i,b⟩; cases b <;> rfl
  right_inv p := by
    rcases p with ⟨⟨l,r⟩,s⟩
    rfl

theorem liSum_pairEquiv {m:ℕ}(w:Option (Fin m×Bool)→ℝ)(s:Option (Fin m×Bool)→Bool):
    liSum w s=pairSum (fun i=>w (some (i,false))) (fun i=>w (some (i,true)))
      (pairSignEquiv m s) (w none) := by
  unfold liSum pairSum signedSum
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairSignEquiv, Equiv.coe_fn_mk,bitSign_li]
  rw [sum_add_distrib]
  ring

theorem signProb_pairs {m:ℕ}(lo hi:Fin m→ℝ)(δ:ℝ):
    signProb (pairX lo hi) (pairY lo hi) (1+δ)=
    prob (signedEvent (fun i=>Real.cos (lo i)) (fun i=>Real.sin (lo i))
      (fun i=>Real.cos (hi i)) (fun i=>Real.sin (hi i)) δ) := by
  unfold signProb
  simp_rw [liSum_pairEquiv]
  simp only [pairX,pairY,pairAngle,ite_false,ite_true,Bool.false_eq_true,Real.cos_zero,Real.sin_zero]
  exact @prob_equiv _ _ (@Pi.instFintype (Option (Fin m×Bool)) (fun _=>Bool)
    (fun a b=>Classical.propDecidable (a=b)) inferInstance inferInstance) _ (pairSignEquiv m) (signedEvent
    (fun i=>Real.cos (lo i)) (fun i=>Real.sin (lo i))
    (fun i=>Real.cos (hi i)) (fun i=>Real.sin (hi i)) δ)

/-- The finite probability for every indexed odd family of planar unit
vectors. All pair/sign transformations and Li's radius-one geometry
and counting theorem are verified internally. -/
theorem literal_lower
    (m:ℕ)(x y:Fin (2*m+1)→ℝ)(hUnit:∀ i,x i^2+y i^2=1)
    (δ:ℝ)(hδ:0<δ)(hd:δ≤1/4) :
    (1/10^12:ℝ)*Real.sqrt δ/((2*m+1:ℕ):ℝ) ≤ signProb x y (1+δ) := by
  obtain ⟨lo,hi,hLi,hmax,hsum,hprob⟩ := li_normalize liPairing m x y hUnit
  rw [hprob,signProb_pairs]
  exact paired_lower (fun i=>Real.cos (lo i)) (fun i=>Real.sin (lo i))
      (fun i=>Real.cos (hi i)) (fun i=>Real.sin (hi i))
      (fun i=>by nlinarith [Real.sin_sq_add_cos_sq (lo i)])
      (fun i=>by nlinarith [Real.sin_sq_add_cos_sq (hi i)])
      liCounting hLi hmax hsum δ hδ hd

#print axioms liSum_pairEquiv
#print axioms signProb_pairs
#print axioms literal_lower
end
end RLONearCritical
