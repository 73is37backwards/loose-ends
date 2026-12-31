module
public import problems.erdos_0983.lean.growth.MiddleRows
public import problems.erdos_0983.lean.growth.MiddleRowSupport
public import problems.erdos_0983.lean.growth.UnionFinal
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

theorem row_union_cover {ι:Type*} [DecidableEq ι] (C:Finset ι) (s:ι→Finset ℕ)
    (y:ℕ) (U:Finset ℕ) (hprime:∀ e∈C,∀ p∈s e,p.Prime)
    (hU:∀ e∈C,rowRest y (s e)⊆U) :
    y.primesLE∪C.biUnion s⊆
      y.primesLE∪U∪C.image (fun e=>rowFirst y (s e))∪C.image (fun e=>rowSecond y (s e)) := by
  intro p hp
  rcases mem_union.mp hp with H|H
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ H))
  obtain ⟨e,he,hp⟩:=mem_biUnion.mp H
  have H := row_cover (hprime e he) (hU e he) hp
  rcases mem_insert.mp H with H|H
  · subst p
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he))
  · rcases mem_insert.mp H with H|H
    · subst p
      exact mem_union_right _ (mem_image_of_mem _ he)
    · exact mem_union_left _ (mem_union_left _ H)

/-- Weighted selection for arbitrary finite rows of prime supports.  The
arithmetic weight callback is supplied separately for smooth rows or unions
of terminal pairs, with repeated supports distinguished by their row labels. -/
theorem middle_select_rows {ι:Type*} [DecidableEq ι] (C:Finset ι)
    (s:ι→Finset ℕ) (Pool:Finset ℕ) (w:ℕ→ℝ) (v:ℕ→ℕ→ℕ→ℝ)
    {n B m u D l y R:ℕ}
    (hB: B≤n) (hm:0<m) (hy:2≤y)
    (hprime:∀ e∈C,∀ p∈s e,p.Prime ∧ p≤B)
    (hcard:∀ e∈C,(s e).card≤u)
    (hpool:∀ e∈C,rowRest y (s e)⊆Pool)
    (hw:∀ p∈Pool,0≤w p ∧ w p≤1)
    (hsize:m*(Nat.log 2 n+2)^2*(u+1)≤C.card)
    (hcap:4*u≤y/2)
    (hsmall:∑ p∈Pool,w p≤((y/2:ℕ):ℝ)/4)
    (hmP:4*B≤m) (hpaths:4*(B+1)<(D/2)^l)
    (hDirect:D*(B+1)+R+(4*l+2)<m)
    (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y)
    (hv:∀ P Q d:ℕ,0<P→0<Q→1≤d→0<v P Q d)
    (hweight:∀ P Q d:ℕ,0<P→0<Q→1≤d→
       ∀ e∈C,P≤rowFirst y (s e)→ rowFirst y (s e)<2*P→
         Q≤rowSecond y (s e)→ rowSecond y (s e)<2*Q→
         (rowRest y (s e)).card=d→v P Q d≤∏ p∈rowRest y (s e),w p)
    (hmargin:∀ P Q d:ℕ,0<P→0<Q→Q≤P→P≤B→y<2*Q→1≤d→d≤u→
       ((2*(2*D*(2*Q)+R+(4*l+2)):ℕ):ℝ)<
       (((m-2*P:ℕ):ℝ)*v P Q d)^2/(8*(2*(P:ℝ)+(m:ℝ)*v P Q d))) :
    ∃ E⊆C,E.card≤2*R+2 ∧ (y.primesLE∪E.biUnion s).card<E.card := by
  classical
  let g := fun e=>rowFirst y (s e)
  let h := fun e=>rowSecond y (s e)
  let F := fun e=>rowRest y (s e)
  have hg : ∀ e∈C,g e≤B := fun e he=>rowFirst_le (fun p hp=>(hprime e he p hp).2)
  have hh : ∀ e∈C,h e≤B := fun e he=>(rowSecond_le_first y (s e)).trans (hg e he)
  have hF : ∀ e∈C,(F e).card≤u := by
    intro e he
    exact (card_le_card (rowRest_subset.trans (filter_subset _ _))).trans (hcard e he)
  have hcode (x:ℕ) (hx:x≤n) : unionBandCode x<Nat.log 2 n+2 := by
    unfold unionBandCode
    split
    · omega
    · have H := Nat.log_mono_right (b:=2) hx
      omega
  obtain ⟨i,j,d,hi,hj,hd,E,hEC,hmE,hcell⟩ := row_cells
    (f:=unionBandCode∘g) (g:=unionBandCode∘h) (h:=fun e=>(F e).card) hm
    (fun e he=>⟨hcode (g e) ((hg e he).trans hB),hcode (h e) ((hh e he).trans hB),hF e he⟩) hsize
  have hWE : y.primesLE.card≤y := primesLE_card_le y
  by_cases hd0:d=0
  · have hEmpty : ∀ e∈E,F e⊆∅ := by
      intro e he
      simp only [subset_empty]
      exact card_eq_zero.mp ((hcell e he).2.2.trans hd0)
    obtain ⟨E',hE'E,hE'c,hcov⟩ := middle_direct_rows E (range (B+1)) y.primesLE g h
      (fun e he=>⟨mem_range.mpr (by have := hg e (hEC he); omega),mem_range.mpr (by have := hh e (hEC he); omega)⟩)
      (by rw [card_range]; omega : (range (B+1)).card<(D/2)^l)
      (by rw [card_range]; exact hDirect.trans_le hmE) hpay hyM hWE
    have H := row_union_cover E' s y ∅ (fun e he p hp=>(hprime e (hEC (hE'E he)) p hp).1)
      (fun e he=>hEmpty e (hE'E he))
    simp only [union_empty] at H
    exact ⟨E',hE'E.trans hEC,by omega,by have := (card_le_card H).trans hcov; omega⟩
  let P := highBand i
  let Q := highBand j
  have hdpos : 1≤d := by omega
  have hband : ∀ e∈E,0<P ∧ P≤g e ∧ g e<2*P ∧ 0<Q ∧ Q≤h e ∧ h e<2*Q := by
    intro e he
    have hc := hcell e he
    have hp : y<h e := rowRest_pos_second (by change 0<(F e).card; rw [hc.2.2]; omega)
    have hph : h e≤g e := rowSecond_le_first y (s e)
    have H := unionBand_spec (g e)
    have J := unionBand_spec (h e)
    rcases H with H|H
    · omega
    rcases J with J|J
    · omega
    rw [show unionBandCode (g e)=i from (hcell e he).1] at H
    rw [show unionBandCode (h e)=j from (hcell e he).2.1] at J
    exact ⟨H.1,H.2.1,H.2.2,J.1,J.2.1,J.2.2⟩
  obtain ⟨e,he⟩ := card_pos.mp (hm.trans_le hmE)
  obtain ⟨hP,hPle,hPgt,hQ,hQle,hQgt⟩:=hband e he
  have hQP : Q≤P := by
    have H := unionBand_mono (rowSecond_le_first y (s e))
    rw [show unionBandCode (g e)=i from (hcell e he).1,show unionBandCode (h e)=j from (hcell e he).2.1] at H
    exact H
  have hPB : P≤B := hPle.trans (hg e (hEC he))
  have hyQ : y<2*Q := by
    have H : y<h e := rowRest_pos_second (by change 0<(F e).card; rw [(hcell e he).2.2]; omega)
    omega
  obtain ⟨E',hE'E,U,hU,hUc,hE'c,hF'U,hcov⟩ :=
    middle_weighted_rows E Pool y.primesLE g h F w hP hQ
      (show 4*P≤m by omega) hmE (fun e he=>⟨(hband e he).2.2.1,(hband e he).2.2.2.2.2⟩) hy hWE
      (hv P Q d hP hQ hdpos) hw
      (fun e he=>⟨hpool e (hEC he),by have := hF e (hEC he); omega,
        hweight P Q d hP hQ hdpos e (hEC he) (hband e he).2.1 (hband e he).2.2.1
          (hband e he).2.2.2.2.1 (hband e he).2.2.2.2.2 (hcell e he).2.2⟩)
      hsmall (show 4*Q<(D/2)^l by omega) hpay hyM
      (hmargin P Q d hP hQ hQP hPB hyQ hdpos hd)
  have H := row_union_cover E' s y U (fun e he p hp=>(hprime e (hEC (hE'E he)) p hp).1) hF'U
  exact ⟨E',hE'E.trans hEC,by omega,by have := (card_le_card H).trans hcov; omega⟩

#print axioms middle_select_rows
end Erdos983Intermediate.Growth
