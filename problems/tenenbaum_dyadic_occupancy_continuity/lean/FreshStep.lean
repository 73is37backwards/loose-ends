module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshConditioning
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshLocal
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioSigns
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open MeasureTheory Set ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def splitIndices {P Q:Finset ℕ} (h:P⊆Q) : Q ≃ P ⊕ (↑(Q\P):Type) where
  toFun i := if hi:i.val∈P then Sum.inl ⟨i.val,hi⟩ else Sum.inr ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
  invFun x := Sum.elim (fun i:P=>⟨i.val,h i.property⟩) (fun i:↑(Q\P)=>⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩) x
  left_inv i := by dsimp; split <;> rfl
  right_inv x := by
    cases x with
    | inl i => simp [i.property]
    | inr i => simp [(Finset.mem_sdiff.mp i.property).2]

def glueSigns {P Q:Finset ℕ} (h:P⊆Q) (σ:P→Fin 3) (τ:↑(Q\P)→Fin 3) : Q→Fin 3 :=
  fun i=>Sum.elim σ τ (splitIndices h i)

theorem signedShift_split {P Q:Finset ℕ} (h:P⊆Q) (ω:PrimeBits Q)
    (σ:P→Fin 3) (τ:↑(Q\P)→Fin 3) :
    signedShift Q ω (glueSigns h σ τ)=
      signedShift P (restrictBits h ω) σ+signedShift (Q\P) (freshBits (P:=P) ω) τ := by
  classical
  unfold signedShift
  let e:=splitIndices h
  let f : Q→ℝ := fun i=>if chosen ω i then triSign (glueSigns h σ τ i)*Real.log i.val else 0
  change (∑ i,f i)=_
  rw [←Equiv.sum_comp e.symm f,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [f,e,glueSigns,splitIndices,restrictBits,chosen,i.property]; rfl
  · apply Finset.sum_congr rfl
    intro i _
    simp [f,e,glueSigns,splitIndices,freshBits,restrictBits,chosen,(Finset.mem_sdiff.mp i.property).2]; rfl

theorem signedShift_zero (P:Finset ℕ) (ω:PrimeBits P) :
    signedShift P ω (fun _=>1)=0 := by
  simp [signedShift,triSign]

theorem signedShift_two (P:Finset ℕ) (ω:PrimeBits P) (p q:P) (hne:p≠q)
    (hp:p∈selectedIndices ω) (hq:q∈selectedIndices ω) :
    ∃ τ:P→Fin 3,signedShift P ω τ=Real.log q.val-Real.log p.val := by
  classical
  let τ : P→Fin 3 := fun i=>if i=p then 0 else if i=q then 2 else 1
  refine ⟨τ,?_⟩
  have hp' : chosen ω p := (Finset.mem_filter.mp hp).2
  have hq' : chosen ω q := (Finset.mem_filter.mp hq).2
  unfold signedShift
  rw [←Finset.sum_subset (Finset.subset_univ ({p,q}:Finset P))]
  · rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton]
    simp [τ,triSign,hp',hq',hne.symm]
    ring
  · intro i _ hi
    have H : i≠p ∧ i≠q := by simpa using hi
    simp [τ,H.1,H.2,triSign]

def noShiftedWitness (P:Finset ℕ) (c η:ℝ) : Finset (PrimeBits P) :=
  Finset.univ.filter (fun ω=>¬∃a∈ratioCenters P ω, |a-c|≤η)

theorem noShiftedWitness_restrict {P Q:Finset ℕ} (h:P⊆Q) (ω:PrimeBits Q) (c η:ℝ)
    (hω : ω∈noShiftedWitness Q c η) :
    restrictBits h ω∈noShiftedWitness P c η := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro H
  obtain ⟨a,ha,hd⟩:=H
  obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp ha
  have he := signedShift_split h ω σ (fun _=>1)
  rw [signedShift_zero,add_zero] at he
  apply (Finset.mem_filter.mp hω).2
  exact ⟨_,Finset.mem_image.mpr ⟨glueSigns h σ (fun _=>1),Finset.mem_univ _,rfl⟩,by rwa [he]⟩

theorem noShiftedWitness_avoidsFresh {P Q:Finset ℕ} (h:P⊆Q) (ω:PrimeBits Q) (c η:ℝ)
    (hω:ω∈noShiftedWitness Q c η) :
    freshBits (P:=P) ω∉shiftedPairWitness (Q\P) (ratioCenters P (restrictBits h ω)) c η := by
  intro H
  obtain ⟨p,hp,q,hq,hpq,a,ha,hd⟩:=(Finset.mem_filter.mp H).2
  obtain ⟨σ,_,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨τ,hτ⟩:=signedShift_two _ _ p q (fun he=>by rw [he] at hpq;omega) hp hq
  have he:=signedShift_split h ω (negSigns σ) τ
  rw [signedShift_neg,hτ] at he
  apply (Finset.mem_filter.mp hω).2
  refine ⟨signedShift Q ω (glueSigns h (negSigns σ) τ),Finset.mem_image.mpr
    ⟨_,Finset.mem_univ _,rfl⟩,?_⟩
  rw [he,show -signedShift P (restrictBits h ω) σ+(Real.log q.val-Real.log p.val)-c=
    Real.log q.val-Real.log p.val-signedShift P (restrictBits h ω) σ-c by ring]
  exact hd

def badRatioPast (P:Finset ℕ) (η b W:ℝ) : Finset (PrimeBits P) :=
  Finset.univ.filter (fun ω=>ratioLength P ω η < b*W ∨ W<selectedLogMass P ω)

/-- Exact next-block recurrence for the no-witness event. -/
theorem shifted_failure_step {P Q:Finset ℕ} (h:P⊆Q) (hp:∀ i : Q,2 ≤ i.val)
    (c η b W ρ σ ε:ℝ)
    (hη:0<η) (hc:η<c) (hW:c+η≤W) (hb:0<b) (hρ:0<ρ) (hσ:0<σ)
    (hγ:ρ*σ*(b/96)≤1) (hsmall:2*(c+3*η)≤b*W/2)
    (hbad:eventProb (badRatioPast P η b W)≤ε)
    (hP0:ρ≤emptyMass (Q\P))
    (hbase:σ≤∑ i∈Finset.univ.filter (fun i:↑(Q\P)=>2*W< Real.log i.val ∧ Real.log i.val<3*W),(1:ℝ)/i.val)
    (hpnt : ∀ U V : ℝ, 2*W≤U → V≤4*W → V-U=2*η →
      |(∑ q∈Finset.univ.filter (fun q:↑(Q\P)=>U<Real.log q.val ∧ Real.log q.val≤V),(1:ℝ)/q.val)-
        (Real.log V-Real.log U)|≤η/(4*W)) :
    eventProb (noShiftedWitness Q c η)≤(1-ρ*σ*(b/96))*eventProb (noShiftedWitness P c η)+ρ*σ*(b/96)*ε := by
  classical
  let F : PrimeBits P→Finset (PrimeBits (Q\P)) := fun ω=>Finset.univ\shiftedPairWitness (Q\P) (ratioCenters P ω) c η
  let γ:=ρ*σ*(b/96)
  have hp' : ∀ i:↑(Q\P),2 ≤ i.val := fun i=>hp ⟨i.val,(Finset.mem_sdiff.mp i.property).1⟩
  let : Nonempty (PrimeBits (Q\P)) := ⟨fun i=>⟨0,by have:=hp' i;omega⟩⟩
  apply prime_failure_bound h (fun i=>by have:=hp i;omega) (noShiftedWitness P c η)
    (badRatioPast P η b W) F ε γ (by dsimp [γ];positivity) hγ hbad
  · intro ω hω hgood
    have hg : b*W≤ratioLength P ω η ∧ selectedLogMass P ω≤W := by
      simpa [badRatioPast,not_or,not_lt] using hgood
    have hvol : b*W≤volume.real (ratioCover η (ratioCenters P ω)) := by
      have H:=ratioSet_volume_eq_halfopen P ω η
      unfold ratioLength at hg
      unfold Measure.real at hg ⊢
      rw [H] at hg
      exact hg.1
    have H := fresh_shifted_success (Q\P) hp' (ratioCenters P ω) W c η b ρ σ
      hη hc hW hb hρ.le hσ.le (ratioCenters_symmetric P ω)
      (fun a ha=>(ratioCenters_abs_le P ω (fun i=>by exact le_trans (by decide : 1≤2) (hp ⟨i.val,h i.property⟩)) a ha).trans hg.2)
      hvol hsmall hP0 hbase hpnt
    dsimp [F,γ]
    rw [eventProb_compl]
    linarith
  · intro ω hω
    exact ⟨noShiftedWitness_restrict h ω c η hω,Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, noShiftedWitness_avoidsFresh h ω c η hω⟩⟩

#print axioms signedShift_split
#print axioms noShiftedWitness_avoidsFresh
#print axioms shifted_failure_step
end
end Occupancy

