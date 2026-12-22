module

public import problems.nathanson_rminimal_bases.lean.LocalGood
public import problems.nathanson_rminimal_bases.lean.RobustAssembly
public import problems.nathanson_rminimal_bases.lean.AnchorCollision

@[expose] public section

open Filter

namespace NathansonRMinimal
namespace Chain

variable (C : Chain)

theorem sparse_D_F {h k r : ℕ} (T : ℕ→Finset ℕ)
    (hgood : ∀j,StageGood h k r (C.s j) (T j) (C.e j))
    (hL : ∀j,(C.e j).L=protection k r j (C.s j))
    (h0 : (C.s 0).F=∅) :
    SparseSet C.D ∧ SparseSet C.F := by
  constructor
  · have H := C.level_density_zero hL (fun j=>(hgood j).level_card)
    have he : densityAt C.D = (fun n : ℕ => (excludedCount C.D n : ℝ)/(n+1 : ℝ)) := by
      funext n
      simp [densityAt,countUpTo,excludedCount]
    rw [he] at H
    exact H
  · have hd : ∀j,(C.e j).del.card≤(C.s (j+1)).D.card^k := by
      intro j
      rw [C.succ_eq]
      exact (hgood j).del_card
    have H := C.del_density_zero h0 hL (fun j=>(hgood j).level_card) hd
    have he : densityAt C.F = (fun n : ℕ => (excludedCount C.F n : ℝ)/(n+1 : ℝ)) := by
      funext n
      simp [densityAt,countUpTo,excludedCount]
    rw [he] at H
    exact H

theorem AOf_eq_residueBasis (h : ℕ) :
    AOf h C.D C.F = residueBasis h C.D C.F := by
  ext n
  unfold AOf residueBasis scaledClass
  simp only [Set.mem_union,Set.mem_image,Set.mem_ofPred_eq]
  constructor <;> rintro (⟨x,hx,he⟩|⟨x,hx,he⟩)
  · exact Or.inl ⟨x,hx,he.symm⟩
  · exact Or.inr ⟨x,hx,by simpa using he.symm⟩
  · exact Or.inl ⟨x,hx,he.symm⟩
  · exact Or.inr ⟨x,hx,by simpa using he.symm⟩

theorem chain_robust {h k r : ℕ} (hk : k+1=h) (hk0 : 0<k) (hr : 0<r)
    (T : ℕ→Finset ℕ) (hgood : ∀j,StageGood h k r (C.s j) (T j) (C.e j))
    (hL : ∀j,(C.e j).L=protection k r j (C.s j))
    (h0 : (C.s 0).F=∅)
    (hanchor : ∀ U V : Multiset ℕ, U.card≤2*k → V.card≤2*k →
      (∀x∈U,x∈(C.s 0).D) → (∀x∈V,x∈(C.s 0).D) → U.sum=V.sum → U=V)
    (a : Fin (2*r)→Finset ℕ) (ha : ∀i,(a i).card=k)
    (ha0 : ∀i,a i⊆(C.s 0).D)
    (hdisj : ∀i j,i≠j→Disjoint (a i) (a j)) :
    ∀ S:Finset ℕ,S.card<r → AsymptoticBasis h (AOf h C.D C.F \ (↑S : Set ℕ)) := by
  classical
  have hh : 2≤h := by omega
  have hkh : k<h := by omega
  have hk' : h-1=k := by omega
  let A := AOf h C.D C.F
  let l := fun i : Fin (2*r) => (a i).val.toList
  have hl : ∀i,(l i).length+1=h := by intro i; simpa [l,ha i] using hk
  have hlD : ∀i x,x∈l i → x∈C.D := by
    intro i x hx
    refine ⟨0,ha0 i ?_⟩
    simpa [l] using hx
  have haD : ∀i,Rep k C.D (a i).val := by
    intro i
    exact ⟨ha i,fun x hx=>⟨0,ha0 i hx⟩⟩
  have halev : ∀i x,x∈a i → C.lev x=0 := by
    intro i x hx
    have hd : x∈C.D := ⟨0,ha0 i hx⟩
    exact (C.lev_eq_zero_iff hd).mpr (ha0 i hx)
  have hldis : ∀i j,i≠j → ∀x∈l i,x∉l j := by
    intro i j hij x hx hy
    exact Finset.disjoint_left.mp (hdisj i j hij) (by simpa [l] using hx) (by simpa [l] using hy)
  have hsep := C.levelSep_of_stageGood T hgood hanchor
  have hg := C.groups_valid T hgood
  have hgr := C.groups_bounded T hgood
  have hEmpty : C.groupLevels 0=∅ := rfl
  have hsums := anchor_list_sum_injective hk0 hsep hEmpty a haD halev hdisj
  have hcollision := collisions_list_count hk0 hr hsep hEmpty hg hgr a haD halev hdisj
  have hsp := C.sparse_D_F T hgood hL h0
  let W := (Finset.univ : Finset (Fin (2*r))).sup (fun i=>(l i).sum)
  have hW : ∀i,(l i).sum≤W := fun i=>Finset.le_sup (f:=fun i=>(l i).sum) (Finset.mem_univ _)
  have haA : ∀i x,x∈l i→h*x+1∈A := fun i x hx=>Or.inl ⟨x,hlD i x hx,rfl⟩
  have hC : ∀ d,(∀j,d∉(C.e j).del) → h*d∈A := by
    intro d hd
    refine Or.inr ⟨d,?_,rfl⟩
    intro hm
    rw [C.F_eq_del h0] at hm
    obtain ⟨j,hj⟩ := hm
    exact hd j hj
  have hdel : ∀ j d,d∈(C.e j).del → ∃ t:List ℕ, t.length=h-1 ∧
      (∀x∈t,x∈C.D) ∧ t.sum+d=(C.e j).N := by
    intro j d hd
    obtain ⟨t,hc,hm,hs⟩ := (hgood j).del_rep d hd
    refine ⟨t.toList,by simpa [hk'] using hc,?_,by simpa using hs⟩
    intro x hx
    refine ⟨j+1,?_⟩
    rw [C.succ_eq]
    exact hm x (by simpa using hx)
  obtain ⟨H,hH⟩ := anchor_high_coverage hh A C.D (fun j=>(C.e j).del)
    (fun j=>(C.e j).L) (fun j=>(C.e j).N)
    (fun j=>(C.e j).N_gt.le) (C.protection_gap hL)
    (fun j x hx=>⟨((C.e j).del_low x hx).le,(C.e j).del_high x hx⟩)
    l W hW hl haA hC hsums hldis hdel (by simpa only [hk'] using hcollision)
  have high : ∀S:Finset ℕ,S.card<r → ∃Q₀,∀Q≥Q₀,(∀j,Q≠(C.e j).N) →
      HasSumRep h (A\(↑S : Set ℕ)) (h*Q+(h-1)) := by
    intro S hS
    refine ⟨H,fun Q hQ hn=>?_⟩
    obtain ⟨t,hc,hs,hm⟩ := hH Q hQ hn S hS
    exact hasSumRep_of_list hc hs hm
  have wit : ∀j (S:Finset ℕ),S.card<r →
      HasSumRep h (A\(↑S : Set ℕ)) (h*(C.e j).N+(h-1)) := by
    intro j S hS
    obtain ⟨t,hc,hs,hm,hd⟩ := (hgood j).witness_reps
    have hrp := rep_avoids_small S hS t hc hs hm hd
    have hM : (C.s (j+1)).M = (C.e j).N := congrArg Stage.M (C.succ_eq j)
    rw [hk',←hM]
    apply (C.rep_freeze (j:=j+1) hkh (↑S : Set ℕ)).mpr
    rw [C.succ_eq]
    exact hrp
  exact robust_of_residues hh (fun j=>(C.e j).N)
    (robust_low hh hr C.D C.F hsp.2 l hl hlD hldis) high wit

end Chain
#print axioms Chain.chain_robust
#print axioms Chain.sparse_D_F
end NathansonRMinimal

