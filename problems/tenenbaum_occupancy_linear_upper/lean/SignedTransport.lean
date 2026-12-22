module
public import problems.tenenbaum_occupancy_linear_upper.lean.EnergyDefs

@[expose] public section
open Finset
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

theorem signedLog_equiv {ι κ:Type*} [Fintype ι] [Fintype κ] (e:ι≃κ) (a:κ→ℝ) (σ:κ→Fin 3) :
    signedLog (a∘e) (σ∘e)=signedLog a σ := by
  unfold signedLog
  exact Fintype.sum_equiv e _ _ (fun i=>rfl)

theorem signWeight_equiv {ι κ:Type*} [Fintype ι] [Fintype κ] (e:ι≃κ) (σ:κ→Fin 3) :
    signWeight (σ∘e)=signWeight σ := by
  unfold signWeight
  exact Fintype.prod_equiv e _ _ (fun i=>rfl)

def arrowCongrLeft {ι κ α:Type*} (e:ι≃κ) : (κ→α)≃(ι→α) where
  toFun := fun f=>f∘e
  invFun := fun f=>f∘e.symm
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem signedCorr_equiv {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e:ι≃κ) (a:κ→ℝ) (u:ℝ) : signedCorr (a∘e) u=signedCorr a u := by
  unfold signedCorr
  symm
  apply Fintype.sum_equiv (arrowCongrLeft e)
  intro x
  change signWeight x*tri (u+signedLog a x) = signWeight (x∘e)*tri (u+signedLog (a∘e) (x∘e))
  rw [signWeight_equiv,signedLog_equiv]

def sumArrowEquiv {ι κ α:Type*} : ((ι⊕κ)→α)≃((ι→α)×(κ→α)) where
  toFun f := (f∘Sum.inl,f∘Sum.inr)
  invFun f := Sum.elim f.1 f.2
  left_inv f := by ext x; cases x <;> rfl
  right_inv f := by cases f; rfl

theorem signedCorr_sum {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a:ι→ℝ) (b:κ→ℝ) (u:ℝ) :
    signedCorr (Sum.elim a b) u = ∑ σ:κ→Fin 3, signWeight σ * signedCorr a (u+signedLog b σ) := by
  unfold signedCorr
  simp only [Finset.mul_sum]
  rw [←Fintype.sum_prod_type (fun x:(κ→Fin 3)×(ι→Fin 3)=>signWeight x.1*(signWeight x.2*tri (u+signedLog b x.1+signedLog a x.2)))]
  apply Fintype.sum_equiv (sumArrowEquiv.trans (Equiv.prodComm _ _))
  intro σ
  unfold signedLog signWeight
  simp only [Fintype.sum_sum_type,Fintype.prod_sum_type]
  simp only [sumArrowEquiv,Equiv.trans_apply,Equiv.prodComm_apply,Sum.elim_inl,Sum.elim_inr]
  dsimp
  ring_nf
  ac_rfl

def unionLabels (P Q:Finset ℕ) (h:Disjoint P Q) : (↑P ⊕ ↑Q) ≃ ↑(P∪Q) :=
  Equiv.ofBijective (fun z=>match z with
    | Sum.inl p=>⟨p.val,mem_union_left _ p.property⟩
    | Sum.inr q=>⟨q.val,mem_union_right _ q.property⟩) (by
      constructor
      · intro x y he
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            have hh : x.val=y.val := congrArg (fun z:↑(P∪Q)=>z.val) he
            exact congrArg Sum.inl (Subtype.ext hh)
          | inr y =>
            have hh : x.val=y.val := congrArg (fun z:↑(P∪Q)=>z.val) he
            exact False.elim (Finset.disjoint_left.mp h x.property (hh.symm ▸ y.property))
        | inr x =>
          cases y with
          | inl y =>
            have hh : x.val=y.val := congrArg (fun z:↑(P∪Q)=>z.val) he
            exact False.elim (Finset.disjoint_left.mp h y.property (hh ▸ x.property))
          | inr y =>
            have hh : x.val=y.val := congrArg (fun z:↑(P∪Q)=>z.val) he
            exact congrArg Sum.inr (Subtype.ext hh)
      · intro z
        rcases mem_union.mp z.property with hp|hq
        · exact ⟨Sum.inl ⟨z.val,hp⟩,Subtype.ext rfl⟩
        · exact ⟨Sum.inr ⟨z.val,hq⟩,Subtype.ext rfl⟩)

theorem squareEnergy_union (P Q:Finset ℕ) (h:Disjoint P Q) :
    squareEnergy (P∪Q)=∑ σ:↑Q→Fin 3, signWeight σ * signedCorr (fun p:↑P=>Real.logb 2 p.val) (signedLog (fun p:↑Q=>Real.logb 2 p.val) σ) := by
  unfold squareEnergy
  rw [←signedCorr_equiv (unionLabels P Q h)]
  have he : (fun p:↑(P∪Q)=>Real.logb 2 p.val)∘unionLabels P Q h = Sum.elim (fun p:↑P=>Real.logb 2 p.val) (fun p:↑Q=>Real.logb 2 p.val) := by
    funext p; cases p <;> rfl
  rw [he,signedCorr_sum]
  simp only [zero_add]

end
end OccupancyLinearUpper

