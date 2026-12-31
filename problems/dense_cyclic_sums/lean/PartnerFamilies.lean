module
public import problems.dense_cyclic_sums.lean.PartnerEnlargement

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {V E ι Q : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq ι] [Fintype ι] [Nonempty ι] [DecidableEq Q]

/-- Every bad vertex and its preimage under every partner permutation. -/
def partnerPreimageBan (P : ι→V≃V) (B : Finset V) : Finset V :=
  B∪(univ : Finset ι).biUnion (fun i => B.map (P i).symm.toEmbedding)

omit [DecidableEq E] [Nonempty ι] [DecidableEq Q] [DecidableEq ι] in
theorem partnerPreimageBan_card (P : ι→V≃V) (B : Finset V) :
    (partnerPreimageBan P B).card≤(Fintype.card ι+1)*B.card := by
  calc
    _ ≤ B.card + ((univ:Finset ι).biUnion (fun i => B.map (P i).symm.toEmbedding)).card :=
      Finset.card_union_le _ _
    _ ≤ B.card + ∑ i : ι, (B.map (P i).symm.toEmbedding).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by simp; ring

omit [DecidableEq E] [Nonempty ι] [DecidableEq Q] [DecidableEq ι] in
/-- Disjointness from the preimage ban ensures every eventual partner image
also avoids the original forbidden set. -/
theorem partnerPreimageBan_avoids (P : ι→V≃V) (B R : Finset V)
    (h : Disjoint R (partnerPreimageBan P B)) :
    Disjoint R B ∧ ∀ i, Disjoint (R.image (P i)) B := by
  refine ⟨Finset.disjoint_of_subset_right Finset.subset_union_left h,?_⟩
  intro i
  apply Finset.disjoint_left.mpr
  intro v hv hb
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
  have hwB : w∈partnerPreimageBan P B := by
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_map.mpr ⟨v,hb,by rw [←he]; exact (P i).symm_apply_apply _⟩⟩
  exact Finset.disjoint_left.mp h hw hwB

/-- Validity of an enlarged and marked helper. The original matching and its
partner edges are both explicitly present and disjoint. -/
def PartnerEnlarged (P : ι→V≃V) (vtx : E→Finset V) (M : Finset E)
    (R S : Finset V) (good : E→Finset ι) (i : E→ι) (A : LocalMark V ι) : Prop :=
  (∀ e∈M,i e∈good e) ∧
  (∀ e∈M,∀ f∈M,e≠f→Disjoint ((vtx e).image (P (i e))) ((vtx f).image (P (i f)))) ∧
  Disjoint (partnerImageUnion P vtx M i) (R∪S) ∧
  A.vertices=R∪partnerImageUnion P vtx M i ∧ A.vertices.card≤2*R.card ∧
  ∀ e∈M,∀ v∈vtx e, v∈A.vertices ∧ P (i e) v∈A.vertices ∧
      A.mark v=(i e,true) ∧ A.mark (P (i e) v)=(i e,false)

omit [Fintype ι] [DecidableEq Q] in
theorem partner_enlarged_exists (P : ι→V≃V) (vtx : E→Finset V)
    (M : Finset E) (R S : Finset V) (good : E→Finset ι)
    (hR : M.biUnion vtx=R)
    (hM : ∀ e∈M,∀ f∈M,e≠f→Disjoint (vtx e) (vtx f))
    (hg : ∀ e∈M, 2*R.card+S.card<(good e).card)
    (hdis : ∀ e∈M,∀ a∈good e,∀ b∈good e,a≠b→
      Disjoint ((vtx e).image (P a)) ((vtx e).image (P b))) :
    ∃ i A, PartnerEnlarged P vtx M R S good i A := by
  obtain ⟨i,hi,hd,ha⟩ := choose_partner_indices P vtx M R S good hR.le hM hg hdis
  obtain ⟨A,hA,hAc,hm⟩ := partner_local_mark P vtx M R i hR hM hd
    (Finset.disjoint_of_subset_right Finset.subset_union_left ha)
  exact ⟨i,A,hi,hd,ha,hA,hAc,hm⟩

/-- The full §7.2 enlargement claim: enough disjoint small helpers give a
linearly large disjoint family of enlarged local objects. The extra m in the
budget also allows empty helpers without reusing their identifiers. -/
theorem many_partner_enlarged (P : ι→V≃V) (vtx : E→Finset V)
    (F : Finset Q) (M : Q→Finset E) (R S : Q→Finset V)
    (good : E→Finset ι) (N m : ℕ)
    (hR : ∀ q∈F,(M q).biUnion vtx=R q)
    (hM : ∀ q∈F,∀ e∈M q,∀ f∈M q,e≠f→Disjoint (vtx e) (vtx f))
    (hsize : ∀ q∈F,(R q).card≤N)
    (hRd : ∀ q∈F,∀ r∈F,q≠r→Disjoint (R q) (R r))
    (hg : ∀ q∈F,∀ e∈M q,2*(R q).card+(S q).card<(good e).card)
    (hdis : ∀ e,∀ a∈good e,∀ b∈good e,a≠b→
      Disjoint ((vtx e).image (P a)) ((vtx e).image (P b)))
    (hbudget : m+(Fintype.card ι+1)*(2*N*m)<F.card) :
    ∃ (s : Finset Q) (idx : Q→E→ι) (A : Q→LocalMark V ι),
      s⊆F ∧ s.card=m ∧
      (∀ q∈s,PartnerEnlarged P vtx (M q) (R q) (S q) good (idx q) (A q)) ∧
      ∀ q∈s,∀ r∈s,q≠r→Disjoint (A q).vertices (A r).vertices := by
  classical
  have H : ∀ j≤m, ∃ (s : Finset Q) (idx : Q→E→ι) (A : Q→LocalMark V ι),
      s⊆F ∧ s.card=j ∧
      (∀ q∈s,PartnerEnlarged P vtx (M q) (R q) (S q) good (idx q) (A q)) ∧
      ∀ q∈s,∀ r∈s,q≠r→Disjoint (A q).vertices (A r).vertices := by
    intro j
    induction j with
    | zero =>
      intro _
      let i₀ : ι := Classical.choice ‹Nonempty ι›
      exact ⟨∅,fun _ _=>i₀,fun _=>⟨∅,fun _=>(i₀,false)⟩,by simp,by simp,by simp,by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨s,idx,A,hs,hsc,hA,hAd⟩ := ih (by omega)
      let B := s.biUnion (fun q => (A q).vertices)
      have hB : B.card≤2*N*j := by
        calc
          _ ≤ ∑ q∈s,(A q).vertices.card := Finset.card_biUnion_le
          _ ≤ ∑ q∈s,2*N := by
            apply Finset.sum_le_sum
            intro q hq
            exact (hA q hq).2.2.2.2.1.trans (Nat.mul_le_mul_left _ (hsize q (hs hq)))
          _ = _ := by simp [hsc,Nat.mul_comm,Nat.mul_left_comm]
      have hBstar := partnerPreimageBan_card P B
      have hBstar' : (partnerPreimageBan P B).card≤(Fintype.card ι+1)*(2*N*m) :=
        hBstar.trans (Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul_left _ (show j≤m by omega))))
      have hsDiff : (F\s).card=F.card-s.card := Finset.card_sdiff_of_subset hs
      have hspace : (partnerPreimageBan P B).card<(F\s).card := by omega
      obtain ⟨q,hq,hqD⟩ := choose_disjoint_candidate (F\s) R (partnerPreimageBan P B)
        (fun a ha b hb => hRd a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1) hspace
      obtain ⟨hqF,hqn⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨iq,Aq,hqA⟩ := partner_enlarged_exists P vtx (M q) (R q) (S q) good
        (hR q hqF) (hM q hqF) (hg q hqF) (fun e _ => hdis e)
      obtain ⟨hqB,hqPB⟩ := partnerPreimageBan_avoids P B (R q) hqD
      have hAqB : Disjoint Aq.vertices B := by
        rw [hqA.2.2.2.1,Finset.disjoint_union_left]
        refine ⟨hqB,?_⟩
        apply Finset.disjoint_left.mpr
        intro v hv hb
        obtain ⟨e,he,hv'⟩ := Finset.mem_biUnion.mp hv
        apply Finset.disjoint_left.mp (hqPB (iq e)) _ hb
        apply Finset.mem_image.mpr
        obtain ⟨w,hw,heq⟩ := Finset.mem_image.mp hv'
        exact ⟨w,by rw [←hR q hqF]; exact Finset.mem_biUnion.mpr ⟨e,he,hw⟩,heq⟩
      let idx' := Function.update idx q iq
      let A' := Function.update A q Aq
      have hqEq : idx' q=iq ∧ A' q=Aq := by simp [idx',A']
      have hsEq (r:Q) (hr:r∈s) : idx' r=idx r ∧ A' r=A r := by
        have hne : r≠q := fun h => hqn (h ▸ hr)
        simp [idx',A',hne]
      refine ⟨insert q s,idx',A',Finset.insert_subset_iff.mpr ⟨hqF,hs⟩,
        by rw [Finset.card_insert_of_notMem hqn,hsc],?_,?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with hr|hr
        · subst r
          rw [hqEq.1,hqEq.2]
          exact hqA
        · rw [(hsEq r hr).1,(hsEq r hr).2]
          exact hA r hr
      · intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with ha|ha
        · subst a
          rcases Finset.mem_insert.mp hb with hb|hb
          · exact False.elim (hne hb.symm)
          · rw [hqEq.2,(hsEq b hb).2]
            exact Finset.disjoint_of_subset_right (fun v hv => Finset.mem_biUnion.mpr ⟨b,hb,hv⟩) hAqB
        · rcases Finset.mem_insert.mp hb with hb|hb
          · subst b
            rw [hqEq.2,(hsEq a ha).2]
            exact (Finset.disjoint_of_subset_right (fun v hv => Finset.mem_biUnion.mpr ⟨a,ha,hv⟩) hAqB).symm
          · rw [(hsEq a ha).2,(hsEq b hb).2]
            exact hAd a ha b hb hne
  exact H m (le_refl _)

end DenseCyclicSums
