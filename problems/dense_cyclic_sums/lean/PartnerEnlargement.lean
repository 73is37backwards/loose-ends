module
public import problems.dense_cyclic_sums.lean.PartnerMaps
public import problems.dense_cyclic_sums.lean.DisjointGreedy

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {V E ι : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq ι]

/-- Images of an edge support under its chosen partner permutation. -/
def partnerImageUnion (P : ι→V≃V) (vtx : E→Finset V) (M : Finset E) (i : E→ι) : Finset V :=
  M.biUnion (fun e => (vtx e).image (P (i e)))

omit [DecidableEq E] [DecidableEq ι] in
theorem partnerImageUnion_card (P : ι→V≃V) (vtx : E→Finset V)
    (M : Finset E) (i : E→ι)
    (hd : ∀ a∈M,∀ b∈M,a≠b→Disjoint (vtx a) (vtx b)) :
    (partnerImageUnion P vtx M i).card≤(M.biUnion vtx).card := by
  calc
    _ ≤ ∑ e∈M,((vtx e).image (P (i e))).card := Finset.card_biUnion_le
    _ ≤ ∑ e∈M,(vtx e).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := (Finset.card_biUnion hd).symm

/-- Choose one partner for each edge of a matching. The source §7.2 greedy
argument is a finite induction, using at most 2|R|+|S| forbidden vertices. -/
theorem choose_partner_indices [Nonempty ι] (P : ι→V≃V) (vtx : E→Finset V)
    (M : Finset E) (R S : Finset V) (good : E→Finset ι)
    (hR : M.biUnion vtx⊆R)
    (hM : ∀ e∈M,∀ f∈M,e≠f→Disjoint (vtx e) (vtx f))
    (hg : ∀ e∈M, 2*R.card+S.card<(good e).card)
    (hdis : ∀ e∈M,∀ a∈good e,∀ b∈good e,a≠b→
      Disjoint ((vtx e).image (P a)) ((vtx e).image (P b))) :
    ∃ i : E→ι, (∀ e∈M,i e∈good e) ∧
      (∀ e∈M,∀ f∈M,e≠f→Disjoint ((vtx e).image (P (i e))) ((vtx f).image (P (i f)))) ∧
      Disjoint (partnerImageUnion P vtx M i) (R∪S) := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice ‹Nonempty ι›,by simp,by simp,by simp [partnerImageUnion]⟩
  | @insert e M he ih =>
    have hsub : M⊆insert e M := Finset.subset_insert _ _
    have hRM : M.biUnion vtx⊆R := fun v hv => hR (Finset.mem_biUnion.mpr
      (by obtain ⟨f,hf,hv⟩ := Finset.mem_biUnion.mp hv; exact ⟨f,hsub hf,hv⟩))
    obtain ⟨i,hi,hidx,havoid⟩ := ih hRM (fun a ha b hb => hM a (hsub ha) b (hsub hb))
      (fun a ha => hg a (hsub ha)) (fun a ha => hdis a (hsub ha))
    let B := R∪S∪partnerImageUnion P vtx M i
    have hc := partnerImageUnion_card P vtx M i (fun a ha b hb => hM a (hsub ha) b (hsub hb))
    have hc' := Finset.card_le_card hRM
    have hB : B.card≤2*R.card+S.card := by
      have h1 := Finset.card_union_le R S
      have h2 := Finset.card_union_le (R∪S) (partnerImageUnion P vtx M i)
      change (R∪S∪partnerImageUnion P vtx M i).card≤_
      omega
    obtain ⟨a,ha,haD⟩ := choose_disjoint_candidate (good e) (fun j => (vtx e).image (P j)) B
      (hdis e (Finset.mem_insert_self _ _)) (hB.trans_lt (hg e (Finset.mem_insert_self _ _)))
    let k (f : E) := if f=e then a else i f
    have hke : k e=a := by simp [k]
    have hk (f : E) (hf:f∈M) : k f=i f := by
      simp [k,show f≠e from fun h => he (h ▸ hf)]
    have hU : partnerImageUnion P vtx M k=partnerImageUnion P vtx M i := by
      unfold partnerImageUnion
      apply Finset.biUnion_congr rfl
      intro f hf
      rw [hk f hf]
    have hBS : R∪S⊆B := Finset.subset_union_left
    have heM (f:E) (hf:f∈M) :
        Disjoint ((vtx e).image (P a)) ((vtx f).image (P (i f))) := by
      apply Finset.disjoint_of_subset_right _ haD
      intro v hv
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_biUnion.mpr ⟨f,hf,hv⟩
    refine ⟨k,?_,?_,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with h|h
      · subst f
        simpa [hke] using ha
      · simpa [hk f h] using hi f h
    · intro f hf g hg hne
      rcases Finset.mem_insert.mp hf with hf|hf
      · subst f
        rcases Finset.mem_insert.mp hg with hg|hg
        · exact False.elim (hne hg.symm)
        · rw [hke,hk g hg]
          exact heM g hg
      · rcases Finset.mem_insert.mp hg with hg|hg
        · subst g
          rw [hke,hk f hf]
          exact (heM f hf).symm
        · rw [hk f hf,hk g hg]
          exact hidx f hf g hg hne
    · unfold partnerImageUnion at ⊢
      rw [Finset.biUnion_insert,hke]
      change Disjoint ((vtx e).image (P a) ∪ partnerImageUnion P vtx M k) (R∪S)
      rw [hU,Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right hBS haD,havoid⟩

omit [DecidableEq ι] in
/-- The enlarged set and its consistent marking, with true on each original
vertex and false on its chosen partner. -/
theorem partner_local_mark [Nonempty ι] (P : ι→V≃V) (vtx : E→Finset V)
    (M : Finset E) (R : Finset V) (i : E→ι)
    (hR : M.biUnion vtx=R)
    (hM : ∀ e∈M,∀ f∈M,e≠f→Disjoint (vtx e) (vtx f))
    (hi : ∀ e∈M,∀ f∈M,e≠f→Disjoint ((vtx e).image (P (i e))) ((vtx f).image (P (i f))))
    (hd : Disjoint (partnerImageUnion P vtx M i) R) :
    ∃ A : LocalMark V ι,
      A.vertices=R∪partnerImageUnion P vtx M i ∧ A.vertices.card≤2*R.card ∧
      ∀ e∈M,∀ v∈vtx e, v∈A.vertices ∧ P (i e) v∈A.vertices ∧
        A.mark v=(i e,true) ∧ A.mark (P (i e) v)=(i e,false) := by
  classical
  let src (v:V) : Prop := ∃ e∈M,v∈vtx e
  let dst (v:V) : Prop := ∃ e∈M,v∈(vtx e).image (P (i e))
  have hs (v:V) (hv:src v) : ∃ e : E, e∈M ∧ v∈vtx e := hv
  have ht (v:V) (hv:dst v) : ∃ e : E, e∈M ∧ v∈(vtx e).image (P (i e)) := hv
  let mark (v : V) : ι×Bool :=
    if h : src v then (i (Classical.choose (hs v h)),true)
    else if h : dst v then (i (Classical.choose (ht v h)),false)
    else (Classical.choice ‹Nonempty ι›,false)
  have hc := partnerImageUnion_card P vtx M i hM
  rw [hR] at hc
  refine ⟨⟨R∪partnerImageUnion P vtx M i,mark⟩,rfl,
    (Finset.card_union_le _ _).trans (by omega),?_⟩
  intro e he v hv
  have hvR : v∈R := by rw [←hR]; exact Finset.mem_biUnion.mpr ⟨e,he,hv⟩
  have hP : P (i e) v∈partnerImageUnion P vtx M i :=
    Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image_of_mem _ hv⟩
  refine ⟨Finset.mem_union_left _ hvR,Finset.mem_union_right _ hP,?_,?_⟩
  · have H : src v := ⟨e,he,hv⟩
    have hC := Classical.choose_spec (hs v H)
    have hE : Classical.choose (hs v H)=e := by
      by_contra hn
      exact Finset.disjoint_left.mp (hM _ hC.1 e he hn) hC.2 hv
    simp [mark,H,hE]
  · have hn : ¬src (P (i e) v) := by
      rintro ⟨f,hf,hvf⟩
      have hfR : P (i e) v∈R := by rw [←hR]; exact Finset.mem_biUnion.mpr ⟨f,hf,hvf⟩
      exact Finset.disjoint_left.mp hd hP hfR
    have H : dst (P (i e) v) := ⟨e,he,Finset.mem_image_of_mem _ hv⟩
    have hC := Classical.choose_spec (ht _ H)
    have hE : Classical.choose (ht _ H)=e := by
      by_contra hh
      exact Finset.disjoint_left.mp (hi _ hC.1 e he hh) hC.2 (Finset.mem_image_of_mem _ hv)
    simp only [mark,dite_eq_right hn,dite_eq_left H]
    exact congrArg (fun e => (i e,false)) hE

end DenseCyclicSums
