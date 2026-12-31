module
public import problems.hollom_portier_souza_near_critical.lean.LiHereditary
public import Mathlib.Combinatorics.SetFamily.HarrisKleitman
public import Mathlib.Combinatorics.Hall.Finite
@[expose] public section
namespace RLONearCritical
open Finset
open scoped Classical
noncomputable section

def liSubsetSign {ι:Type*}[Fintype ι][DecidableEq ι] : Finset ι ≃ (ι→Bool) where
  toFun S i := decide (i∈S)
  invFun σ := univ.filter (fun i=>σ i=true)
  left_inv S := by ext i; simp
  right_inv σ := by funext i; simp

theorem li_subset_sign_mono {ι:Type*}[Fintype ι][DecidableEq ι]
    {S T:Finset ι}(h:S⊆T)(i:ι):liSubsetSign S i≤liSubsetSign T i:=by
  simp [liSubsetSign,Bool.le_iff_imp]
  exact @h i

theorem li_subset_sum {ι:Type*}[Fintype ι][DecidableEq ι]
    (w:ι→ℝ)(S:Finset ι):liSum w (liSubsetSign S)=2*∑ i∈S,w i-∑ i,w i:=by
  unfold liSum
  rw [←sum_sdiff (subset_univ S)]
  have he : (∑ i∈univ\S,liSign (liSubsetSign S i)*w i)= -(∑ i∈univ\S,w i):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simp [liSign,liSubsetSign,(mem_sdiff.mp hi).2]
  have hf : (∑ i∈S,liSign (liSubsetSign S i)*w i)=∑ i∈S,w i:=by
    apply sum_congr rfl
    intro i hi
    simp [liSign,liSubsetSign,hi]
  rw [he,hf]
  rw [←sum_sdiff (subset_univ S) (f:=w)]
  ring

theorem li_balance_matching {ι:Type}[Fintype ι][DecidableEq ι][Nonempty ι]
    (w:ι→ℝ)(hw:∀ i,0≤w i):
    ∃ (L:Finset (Finset ι))(e:(↥L×Bool)≃(ι→Bool)),
      ∀ l:↥L,(∀ i,e (l,false) i≤e (l,true) i) ∧
        liSum w (e (l,false))≤0 ∧ 0≤liSum w (e (l,true)):=by
  let p:=Classical.choice (inferInstance : Nonempty ι)
  let W (S:Finset ι):ℝ:=liSum w (liSubsetSign S)
  let U:Finset (Finset ι):=univ.filter (fun S=>0<W S ∨ W S=0 ∧ p∈S)
  have memU (S:Finset ι):S∈U ↔ 0<W S ∨ W S=0 ∧ p∈S:=by simp [U]
  have mono {S T:Finset ι}(h:S⊆T):W S≤W T:=by
    dsimp [W]
    rw [li_subset_sum,li_subset_sum]
    linarith [sum_le_sum_of_subset_of_nonneg h (fun i _ _=>hw i)]
  have upper:IsUpperSet (U:Set (Finset ι)):=by
    intro S T hST hS
    change S∈U at hS
    change T∈U
    rw [memU] at hS ⊢
    obtain h|⟨h,hp⟩:=hS
    · exact Or.inl (h.trans_le (mono hST))
    · have hT:=mono hST
      by_cases hpos:0<W T
      · exact Or.inl hpos
      · exact Or.inr ⟨by linarith,hST hp⟩
  have neg (S:Finset ι):W Sᶜ = -W S:=by
    dsimp [W]
    rw [li_subset_sum,li_subset_sum]
    linarith [sum_compl_add_sum S w]
  have half:Uᶜ.card=U.card:=by
    apply card_bijective (fun S:Finset ι=>Sᶜ) (Function.Involutive.bijective compl_compl)
    intro S
    rw [mem_compl,memU,memU,neg,mem_compl]
    rcases lt_trichotomy (W S) 0 with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  let R (S:↥(Uᶜ))(T:↥U):Prop:=S.val⊆T.val
  have hall (A:Finset ↥(Uᶜ)):A.card≤(univ.filter (fun T=>∃ S∈A,R S T)).card:=by
    let B:Finset (Finset ι):=univ.filter (fun T=>∃ S∈A,S.val⊆T)
    have hB:IsUpperSet (B:Set (Finset ι)):=by
      intro X Y hXY hX
      change X∈B at hX
      change Y∈B
      simp only [B,mem_filter,mem_univ,true_and] at hX ⊢
      obtain ⟨S,hS,hsub⟩:=hX
      exact ⟨S,hS,hsub.trans hXY⟩
    have corr:=hB.le_card_inter_finset upper
    have total : 2^Fintype.card ι=2*U.card:=by
      have E:=card_compl_add_card U
      rw [half] at E
      simpa [Fintype.card_finset,two_mul,add_comm] using E.symm
    rw [total] at corr
    have hpos:0<U.card:=by
      have H:=Nat.two_pow_pos (Fintype.card ι)
      omega
    have hratio:B.card≤2*(B∩U).card:=by nlinarith
    have embA : A.card≤(B\U).card:=by
      let f:=Function.Embedding.subtype (fun S:Finset ι=>S∈Uᶜ)
      rw [←card_map f]
      apply card_le_card
      intro S hS
      obtain ⟨X,hX,rfl⟩:=mem_map.mp hS
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,X,hX,Subset.rfl⟩,mem_compl.mp X.property⟩
    have countN : (univ.filter (fun T:↥U=>∃ S∈A,R S T)).card=(B∩U).card:=by
      let f:=Function.Embedding.subtype (fun S:Finset ι=>S∈U)
      rw [←card_map f]
      congr 1
      ext T
      simp only [mem_map,mem_filter,mem_univ,true_and,mem_inter,B,R,f,Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨X,hX,rfl⟩
        exact ⟨hX,X.property⟩
      · rintro ⟨hX,hU⟩
        exact ⟨⟨T,hU⟩,hX,rfl⟩
    rw [countN]
    have split:=card_sdiff_add_card_inter B U
    omega
  let adj (S:↥(Uᶜ)):Finset ↥U:=univ.filter (R S)
  have hcHall (A:Finset ↥(Uᶜ)):A.card≤(A.biUnion adj).card:=by
    convert hall A using 1
    congr 1
    ext x
    simp [adj,mem_biUnion]
  obtain ⟨f,hf,hR'⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hcHall
  have hR (S:↥(Uᶜ)):R S (f S):=(mem_filter.mp (hR' S)).2
  have hc:Fintype.card ↥(Uᶜ)=Fintype.card ↥U:=by simpa only [Fintype.card_coe] using half
  let g : ↥(Uᶜ)≃↥U:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hc⟩)
  let F (z:↥(Uᶜ)×Bool):Finset ι:=if z.2 then (g z.1).val else z.1.val
  have H (z:↥(Uᶜ)×Bool):F z∈U ↔ z.2=true:=by
    rcases z with ⟨S,v⟩
    cases v <;> simp [F,mem_compl.mp S.property,(g S).property]
  have Fbij:Function.Bijective F:=by
    constructor
    · rintro ⟨S,v⟩ ⟨T,v'⟩ e
      have hv:v=v':=by
        have E:(v=true)↔(v'=true):=by rw [←H (S,v),←H (T,v'),e]
        cases v <;> cases v' <;> simp_all
      subst v'
      suffices S=T by simp [this]
      cases v
      · exact Subtype.ext e
      · exact g.injective (Subtype.ext e)
    · intro S
      by_cases h:S∈U
      · exact ⟨(g.symm ⟨S,h⟩,true),by simp [F]⟩
      · exact ⟨(⟨S,mem_compl.mpr h⟩,false),rfl⟩
  refine ⟨Uᶜ,(Equiv.ofBijective F Fbij).trans liSubsetSign,?_⟩
  intro l
  change (∀ i,liSubsetSign l.val i≤liSubsetSign (g l).val i) ∧ W l.val≤0 ∧ 0≤W (g l).val
  refine ⟨li_subset_sign_mono (hR l),?_,?_⟩
  · have H:=mem_compl.mp l.property
    rw [memU] at H
    exact le_of_not_gt (fun h=>H (Or.inl h))
  · have H:=(memU _).mp (g l).property
    rcases H with h|⟨h,_⟩ <;> linarith
#print axioms li_balance_matching
end
end RLONearCritical
