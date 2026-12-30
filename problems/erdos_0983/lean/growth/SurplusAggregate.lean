module
public import problems.erdos_0983.lean.growth.Surplus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α:Type*} [DecidableEq α]

def goodFibers (C:Finset ℕ) (g:ℕ→ℕ) (Q:Finset ℕ) : Finset ℕ :=
  Q.filter (fun q=>2≤(C.filter (fun i=>g i=q)).card)

theorem goodFibers_mass (C Q:Finset ℕ) (g:ℕ→ℕ)
    (hg:∀ i∈C,g i∈Q) :
    C.card-Q.card≤∑ q∈goodFibers C g Q,(C.filter (fun i=>g i=q)).card := by
  classical
  have H := card_eq_sum_card_fiberwise hg
  rw [←sum_filter_add_sum_filter_not (s:=Q) (p:=fun q=>2≤(C.filter (fun i=>g i=q)).card)] at H
  have J : ∑ q∈Q.filter (fun q=>¬2≤(C.filter (fun i=>g i=q)).card),
      (C.filter (fun i=>g i=q)).card≤Q.card := by
    calc
      _≤∑ _q∈Q.filter (fun q=>¬2≤(C.filter (fun i=>g i=q)).card),1 :=
        sum_le_sum (fun q hq=>by have := (mem_filter.mp hq).2; omega)
      _≤Q.card := by simp; exact card_le_card (filter_subset _ _)
  change C.card= (∑ q∈goodFibers C g Q,(C.filter (fun i=>g i=q)).card)+_ at H
  omega

theorem fiber_surplus_sum (C Q:Finset ℕ) (g:ℕ→ℕ) (F:ℕ→Finset α) (U:Finset α)
    (hg:∀ i∈C,g i∈Q) :
    ∑ q∈Q,surplusCount (C.filter (fun i=>g i=q)) F U =
      (successSet C F U).card-((successSet C F U).image g).card := by
  classical
  let S:=successSet C F U
  have hmap : ∀ i∈S,g i∈Q := fun i hi=>hg i (mem_filter.mp hi).1
  have hcard := card_eq_sum_card_fiberwise hmap
  have H (q:ℕ) : surplusCount (C.filter (fun i=>g i=q)) F U=(S.filter (fun i=>g i=q)).card-1 := by
    unfold surplusCount
    congr 1
    have H' : successSet (C.filter (fun i=>g i=q)) F U = S.filter (fun i=>g i=q) := by
      ext i
      simp only [successSet,S,mem_filter]
      tauto
    rw [H']
  have hi : ∑ q∈Q,(if q∈S.image g then 1 else 0)= (S.image g).card := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have he : Q.filter (fun q=>q∈S.image g)=S.image g := by
      ext q
      simp only [mem_filter]
      constructor
      · exact And.right
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact ⟨hmap i hi,h⟩
    rw [he]
    rfl
  have hsplit : ∑ q∈Q,(S.filter (fun i=>g i=q)).card =
      (∑ q∈Q,surplusCount (C.filter (fun i=>g i=q)) F U)+(∑ q∈Q,if q∈S.image g then 1 else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    rw [H]
    by_cases h : q∈S.image g
    · rw [ite_eq_left h]
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      have hp : 0<(S.filter (fun i=>g i=q)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
      omega
    · rw [ite_eq_right h]
      have he : S.filter (fun i=>g i=q)=∅ := by
        apply filter_eq_empty_iff.mpr
        intro i hi he
        exact h (mem_image.mpr ⟨i,hi,he⟩)
      simp [he]
  change _=S.card-(S.image g).card
  omega

theorem capped_surplus_aggregate (P C Q:Finset ℕ) (w:ℕ→ℝ) (g:ℕ→ℕ) (F:ℕ→Finset ℕ)
    {cap T:ℕ} {v:ℝ}
    (hv:0≤v) (hv1:v≤1) (hm:Q.card<C.card) (hcap:0<cap)
    (hw:∀ p∈P,0≤w p ∧ w p≤1)
    (hg:∀ i∈C,g i∈Q)
    (hF:∀ i∈C,F i⊆P ∧ 4*(F i).card≤cap ∧ v≤∏ p∈F i,w p)
    (hsmall:∑ p∈P,w p≤(cap:ℝ)/4)
    (hlarge:(T:ℝ)<(((C.card-Q.card:ℕ):ℝ)*v)^2/(8*((Q.card:ℝ)+(C.card:ℝ)*v))) :
    ∃ U⊆P,U.card≤cap ∧ T<(successSet C F U).card-((successSet C F U).image g).card := by
  classical
  let G := goodFibers C g Q
  let c := fun q:ℕ=>((C.filter (fun i=>g i=q)).card:ℝ)
  let J := P.powerset.filter (fun U=>U.card≤cap)
  have hc : ∀ q,0≤c q := fun q=>by positivity
  have hGsub : G⊆Q := filter_subset _ _
  have hsumLo : ((C.card-Q.card:ℕ):ℝ)≤∑ q∈G,c q := by
    dsimp [G,c]
    exact_mod_cast goodFibers_mass C Q g hg
  have hsumHi : ∑ q∈G,c q≤C.card := by
    have H : ∑ q∈Q,c q=(C.card:ℝ) := by
      dsimp [c]
      exact_mod_cast (card_eq_sum_card_fiberwise hg).symm
    rw [←H]
    exact sum_le_sum_of_subset_of_nonneg hGsub (fun q _ _=>hc q)
  have hQpos : 0<Q.card := by
    have hCpos : 0<C.card := (Nat.zero_le _).trans_lt hm
    obtain ⟨i,hi⟩ := card_pos.mp hCpos
    exact card_pos.mpr ⟨g i,hg i hi⟩
  have hGpos : 0<G.card := by
    by_contra! h
    have he : G=∅ := card_eq_zero.mp (by omega)
    rw [he,sum_empty] at hsumLo
    exact (not_le_of_gt (by exact_mod_cast (show 0<C.card-Q.card by omega))) hsumLo
  have hden : 0<∑ q∈G,(1+c q*v) := by
    obtain ⟨q,hq⟩ := card_pos.mp hGpos
    exact sum_pos' (fun q hq=>by positivity) ⟨q,hq,by positivity⟩
  have hQden : 0<(Q.card:ℝ)+(C.card:ℝ)*v := by positivity
  have hTitu := sq_sum_div_le_sum_sq_div G (fun q=>c q*v) (g:=fun q=>1+c q*v) (fun q hq=>by positivity)
  have hDle : ∑ q∈G,(1+c q*v)≤(Q.card:ℝ)+(C.card:ℝ)*v := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_mul]
    have H : (G.card:ℝ)≤Q.card := by exact_mod_cast card_le_card hGsub
    linarith [mul_le_mul_of_nonneg_right hsumHi hv]
  have hNle : (((C.card-Q.card:ℕ):ℝ)*v)^2≤(∑ q∈G,c q*v)^2 := by
    rw [←sum_mul]
    gcongr
  have hfrac : (((C.card-Q.card:ℕ):ℝ)*v)^2/((Q.card:ℝ)+(C.card:ℝ)*v)≤
      ∑ q∈G,(c q*v)^2/(1+c q*v) := by
    exact (div_le_div_of_nonneg_right hNle hQden.le).trans ((div_le_div_of_nonneg_left (sq_nonneg _) hden hDle).trans hTitu)
  have hsum :
      (1/8:ℝ)*∑ q∈G,(c q*v)^2/(1+c q*v) ≤
        ∑ U∈J,(∑ q∈G,(surplusCount (C.filter (fun i=>g i=q)) F U:ℝ))*mass P U w := by
    rw [mul_sum]
    calc
      _≤∑ q∈G,∑ U∈J,(surplusCount (C.filter (fun i=>g i=q)) F U:ℝ)*mass P U w := by
        apply sum_le_sum
        intro q hq
        have hq2 := (mem_filter.mp hq).2
        have hFlocal : ∀ i∈C.filter (fun i=>g i=q),F i⊆P ∧ v≤∏ p∈F i,w p :=
          fun i hi=>⟨(hF i (mem_filter.mp hi).1).1,(hF i (mem_filter.mp hi).1).2.2⟩
        have hcaplocal : ∀ i∈C.filter (fun i=>g i=q),F i⊆P ∧ 4*(F i).card≤cap :=
          fun i hi=>⟨(hF i (mem_filter.mp hi).1).1,(hF i (mem_filter.mp hi).1).2.1⟩
        have H := expected_surplus_lower P w (C.filter (fun i=>g i=q)) F hv hv1 hq2 hw hFlocal
        have K := capped_surplus_half P w (C.filter (fun i=>g i=q)) F hcap hw hcaplocal hsmall
        have L := (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤1/2)).trans K
        convert L using 1
        dsimp [c]
        field_simp
        ring
      _=_ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro U hU
        rw [sum_mul]
  have hbudget : ∀ U,∑ q∈G,(surplusCount (C.filter (fun i=>g i=q)) F U:ℝ)≤
      ((successSet C F U).card-((successSet C F U).image g).card:ℕ) := by
    intro U
    calc
      _≤∑ q∈Q,(surplusCount (C.filter (fun i=>g i=q)) F U:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hGsub (fun q hq _=>by positivity)
      _=_ := by exact_mod_cast fiber_surplus_sum C Q g F U hg
  by_contra! hno
  have H : ∑ U∈J,(∑ q∈G,(surplusCount (C.filter (fun i=>g i=q)) F U:ℝ))*mass P U w≤T := by
    calc
      _≤∑ U∈J,(T:ℝ)*mass P U w := by
        apply sum_le_sum
        intro U hU
        have hu := mem_filter.mp hU
        exact mul_le_mul_of_nonneg_right ((hbudget U).trans (by exact_mod_cast hno U (mem_powerset.mp hu.1) hu.2))
          (mass_nonneg (mem_powerset.mp hu.1) hw)
      _≤∑ U∈P.powerset,(T:ℝ)*mass P U w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun U hu _=>mul_nonneg (by positivity) (mass_nonneg (mem_powerset.mp hu) hw))
      _=_ := by rw [←mul_sum,mass_total,mul_one]
  have J' := (mul_le_mul_of_nonneg_left hfrac (by norm_num : (0:ℝ)≤1/8)).trans (hsum.trans H)
  linarith [show (1/8:ℝ)*((((C.card-Q.card:ℕ):ℝ)*v)^2/((Q.card:ℝ)+(C.card:ℝ)*v))=
    (((C.card-Q.card:ℕ):ℝ)*v)^2/(8*((Q.card:ℝ)+(C.card:ℝ)*v)) by field_simp]

#print axioms capped_surplus_aggregate
end Erdos983Intermediate.Growth
