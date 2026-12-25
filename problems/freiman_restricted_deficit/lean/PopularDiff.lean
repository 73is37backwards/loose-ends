module

public import problems.freiman_restricted_deficit.lean.PopularBox

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

lemma fiberDiff_card (A : Finset ℤ) (s : ℤ) :
    (fiberDiff A s).card=reps A s := by
  rw [card_centerDiffs]
  congr 1
  ext a
  simp [reflectedDomain]

lemma top_fiber_disjoint (N : ℤ) (hN:3≤N) (d : ℕ) {s t : ℤ}
    (hs : s∈topSums N d) (ht : t∈topSums N d) (hst : s≠t) :
    Disjoint (fiberDiff (intBox N d) s) (fiberDiff (intBox N d) t) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  obtain ⟨w,_,rfl⟩ := mem_image.mp ht
  obtain ⟨a,ha,b,hb,hs,hd⟩ := mem_fiberDiff.mp hz
  obtain ⟨a',ha',b',hb',ht,hd'⟩ := mem_fiberDiff.mp hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb'
  rw [←code_add] at hs ht
  rw [←code_sub] at hd hd'
  have hsumx := code_inj hN (x:=fun i=>x i+y i) (y:=centerVec v) (by
    intro i
    have X:=vec_bounds hx i
    have Y:=vec_bounds hy i
    have V:=center_bounds v i
    rw [abs_le]
    omega) hs
  have hsumu := code_inj hN (x:=fun i=>u i+p i) (y:=centerVec w) (by
    intro i
    have U:=vec_bounds hu i
    have P:=vec_bounds hp i
    have W:=center_bounds w i
    rw [abs_le]
    omega) ht
  have hdiff := code_inj hN (x:=fun i=>x i-y i) (y:=fun i=>u i-p i) (by
    intro i
    have X:=vec_bounds hx i
    have Y:=vec_bounds hy i
    have U:=vec_bounds hu i
    have P:=vec_bounds hp i
    rw [abs_le]
    omega) (hd.trans hd'.symm)
  have hc : centerVec v=centerVec w := by
    funext i
    have H := congrFun hsumx i
    have J := congrFun hsumu i
    have K := congrFun hdiff i
    have V := center_bounds v i
    have W := center_bounds w i
    change x i+y i=centerVec v i at H
    change u i+p i=centerVec w i at J
    change x i-y i=u i-p i at K
    have he : centerVec v i-centerVec w i=2*(x i-u i) := by omega
    omega
  exact hst (congrArg (code N) hc)

lemma card_fullDiff_top (N : ℤ) (hN:3≤N) (d : ℕ) (S : Finset ℤ)
    (hS : S⊆topSums N d) :
    (fullDiff (intBox N d) S).card=S.card*((2*N-2).toNat)^d := by
  unfold fullDiff
  rw [card_biUnion (fun s hs t ht hst => top_fiber_disjoint N hN d (hS hs) (hS ht) hst)]
  rw [sum_congr rfl (fun s hs=> (fiberDiff_card _ _).trans (reps_topSums N hN d (hS hs)))]
  simp

/-- All pairs having a sum in the selected sum set. -/
def fullGraph (A S : Finset ℤ) : Finset (ℤ×ℤ) := (A ×ˢ A).filter (fun p=>p.1+p.2∈S)

lemma fullGraph_subset (A S : Finset ℤ) : fullGraph A S⊆A×ˢA := filter_subset _ _

lemma sum_fullGraph (A S : Finset ℤ) (hS : ∀ s∈S, 0<reps A s) :
    sumSet (fullGraph A S)=S := by
  ext s
  constructor
  · intro hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hp).2
  · intro hs
    obtain ⟨a,ha⟩ := card_pos.mp (hS s hs)
    obtain ⟨ha,hb⟩ := mem_fiber.mp ha
    exact mem_image.mpr ⟨(a,s-a),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by simpa⟩,by simp⟩

lemma diff_fullGraph (A S : Finset ℤ) : diffSet (fullGraph A S)=fullDiff A S := by
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hS⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨_,hS,mem_fiberDiff.mpr ⟨_,ha,_,hb,rfl,rfl⟩⟩
  · intro hz
    obtain ⟨s,hs,hz⟩ := mem_biUnion.mp hz
    obtain ⟨a,ha,b,hb,hab,hz⟩ := mem_fiberDiff.mp hz
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by simpa [hab]⟩,hz⟩

#print axioms card_fullDiff_top
#print axioms sum_fullGraph
#print axioms diff_fullGraph
end FreimanRestricted.Popular
