module
public import problems.erdos_0983.lean.growth.SurplusCount
public import problems.erdos_0983.lean.growth.Harris
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {α:Type*} [DecidableEq α]

theorem eventMass_all_fail (P:Finset α) (w:α→ℝ) (C:Finset ℕ) (F:ℕ→Finset α)
    (hw:∀ p∈P,0≤w p ∧ w p≤1) :
    ∏ i∈C,eventMass P w (fun U=>¬F i⊆U) ≤
      eventMass P w (fun U=>∀ i∈C,¬F i⊆U) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [eventMass,mass_total]
  | insert i C hi ih =>
    rw [prod_insert hi]
    refine (mul_le_mul_of_nonneg_left ih (eventMass_nonneg _ hw)).trans ?_
    have H := eventMass_harris P w (fun U=>¬F i⊆U) (fun U=>∀ j∈C,¬F j⊆U) hw
      (fun h hno hF=>hno (hF.trans h))
      (fun h hno j hj hF=>hno j hj (hF.trans h))
    exact H.trans (eventMass_mono hw (fun U _ h j hj=>by
      rcases mem_insert.mp hj with rfl|hj
      · exact h.1
      · exact h.2 j hj))

theorem eventMass_fail_eq (P:Finset α) (w:α→ℝ) {F:Finset α} (hF:F⊆P) :
    eventMass P w (fun U=>¬F⊆U)=1-∏ p∈F,w p := by
  classical
  have H := sum_filter_add_sum_filter_not (s:=P.powerset) (p:=fun U=>F⊆U) (f:=fun U=>mass P U w)
  rw [mass_total,mass_forced hF] at H
  rw [eventMass_eq]
  linarith only [H]

theorem uniform_sum_prod_lower (C:Finset ℕ) (p:ℕ→ℝ) {v:ℝ}
    (hv:0≤v) (hv1:v≤1) (hp:∀ i∈C,v≤p i ∧ p i≤1) :
    (C.card:ℝ)*v-1+(1-v)^C.card ≤ ∑ i∈C,p i -1+∏ i∈C,(1-p i) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert i C hi ih =>
    have hpC : ∀ j∈C,v≤p j ∧ p j≤1 := fun j hj=>hp j (mem_insert_of_mem hj)
    have hpi := hp i (mem_insert_self _ _)
    have hprod : ∏ j∈C,(1-p j)≤(1-v)^C.card := by
      calc
        _≤∏ _j∈C,(1-v) := prod_le_prod₀ (fun j hj=>by linarith [(hpC j hj).2])
          (fun j hj=>by linarith [(hpC j hj).1])
        _=_ := by simp
    have hprod1 : (1-v)^C.card≤1 := pow_le_one₀ (by linarith) (by linarith)
    have J := mul_le_mul hpi.1 (sub_le_sub_left hprod 1) (by linarith) (hv.trans hpi.1)
    rw [card_insert_of_notMem hi,Nat.cast_succ,pow_succ,sum_insert hi,prod_insert hi]
    linarith only [ih hpC,J]

theorem expected_surplus_lower (P:Finset α) (w:α→ℝ) (C:Finset ℕ) (F:ℕ→Finset α)
    {v:ℝ} (hv:0≤v) (hv1:v≤1) (hm:2≤C.card)
    (hw:∀ p∈P,0≤w p ∧ w p≤1)
    (hF:∀ i∈C,F i⊆P ∧ v≤∏ p∈F i,w p) :
    ((C.card:ℝ)*v)^2/(4*(1+(C.card:ℝ)*v)) ≤
      ∑ U∈P.powerset,(surplusCount C F U:ℝ)*mass P U w := by
  classical
  let q := fun i=>∏ p∈F i,w p
  have hq : ∀ i∈C,v≤q i ∧ q i≤1 := by
    intro i hi
    refine ⟨(hF i hi).2,?_⟩
    exact prod_le_one₀ (fun p hp=>(hw p ((hF i hi).1 hp)).1)
      (fun p hp=>(hw p ((hF i hi).1 hp)).2)
  have Hfail := eventMass_all_fail P w C F hw
  have he : ∏ i∈C,eventMass P w (fun U=>¬F i⊆U)=∏ i∈C,(1-q i) := by
    apply prod_congr rfl
    intro i hi
    exact eventMass_fail_eq P w (hF i hi).1
  rw [he] at Hfail
  have hExp : ∑ U∈P.powerset,((successSet C F U).card:ℝ)*mass P U w=∑ i∈C,q i := by
    calc
      _=∑ U∈P.powerset,∑ i∈C,if F i⊆U then mass P U w else 0 := by
        apply sum_congr rfl
        intro U hU
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        rfl
      _=∑ i∈C,∑ U∈P.powerset.filter (fun U=>F i⊆U),mass P U w := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [sum_filter]
      _=_ := sum_congr rfl (fun i hi=>mass_forced (hF i hi).1 w)
  have hidentity :
      ∑ U∈P.powerset,(surplusCount C F U:ℝ)*mass P U w =
      ∑ i∈C,q i -1+eventMass P w (fun U=>∀ i∈C,¬F i⊆U) := by
    calc
      _ = ∑ U∈P.powerset,(((successSet C F U).card:ℝ)*mass P U w-mass P U w+
          (if ∀ i∈C,¬F i⊆U then mass P U w else 0)) := by
        apply sum_congr rfl
        intro U hU
        rw [surplus_card_identity]
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,hExp,mass_total]
        congr 1
        rw [eventMass_eq,sum_filter]
  rw [hidentity]
  exact (surplus_uniform_lower hm hv hv1).trans ((uniform_sum_prod_lower C q hv hv1 hq).trans (by linarith))

theorem capped_surplus_half (P:Finset α) (w:α→ℝ) (C:Finset ℕ) (F:ℕ→Finset α) {cap:ℕ}
    (hcap:0<cap) (hw:∀ p∈P,0≤w p ∧ w p≤1)
    (hF:∀ i∈C,F i⊆P ∧ 4*(F i).card≤cap)
    (hsmall:∑ p∈P,w p≤(cap:ℝ)/4) :
    (1/2:ℝ)*∑ U∈P.powerset,(surplusCount C F U:ℝ)*mass P U w ≤
      ∑ U∈P.powerset.filter (fun U=>U.card≤cap),(surplusCount C F U:ℝ)*mass P U w := by
  classical
  let I := (C×ˢ C).filter (fun ij=>ij.2 < ij.1)
  let A (ij:ℕ×ℕ) (U:Finset α) := F ij.1 ∪ F ij.2⊆U ∧ ∀ z∈C,z < ij.2→¬F z⊆U
  have hcount (U:Finset α) : I.filter (fun ij=>A ij U)=firstSuccessPairs C F U := by
    ext ij
    simp only [I,A,firstSuccessPairs,mem_filter,union_subset_iff]
    tauto
  have hswap (J:Finset (Finset α)) :
      ∑ U∈J,(surplusCount C F U:ℝ)*mass P U w =
        ∑ ij∈I,∑ U∈J.filter (A ij),mass P U w := by
    calc
      _=∑ U∈J,∑ ij∈I,if A ij U then mass P U w else 0 := by
        apply sum_congr rfl
        intro U hu
        rw [←sum_filter,sum_const,nsmul_eq_mul,hcount,firstSuccessPairs_card]
      _=_ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro ij hij
        rw [sum_filter]
  rw [hswap,hswap,mul_sum]
  apply sum_le_sum
  intro ij hij
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
  have H : ((F ij.1 ∪ F ij.2).card:ℝ)≤(cap:ℝ)/2 := by
    have H' := card_union_le (F ij.1) (F ij.2)
    have H1 := (hF _ hi).2
    have H2 := (hF _ hj).2
    have J : (F ij.1 ∪ F ij.2).card*2≤cap := by omega
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast J)
  have hE : ∀ {U V:Finset α},U⊆V→(∀ z∈C,z < ij.2→¬F z⊆V)→(∀ z∈C,z < ij.2→¬F z⊆U) := by
    intro U V huv H z hz hzlt hFU
    exact H z hz hzlt (hFU.trans huv)
  have HH := mass_forced_downward_cap (fun U=>∀ z∈C,z < ij.2→¬F z⊆U) hcap
      (union_subset (hF _ hi).1 (hF _ hj).1) hw H hsmall hE
  rw [eventMass_eq,eventMass_eq] at HH
  have he : (P.powerset.filter (fun U=>U.card≤cap)).filter (A ij) =
      P.powerset.filter (fun U=>F ij.1 ∪ F ij.2⊆U ∧ (∀ z∈C,z < ij.2→¬F z⊆U) ∧ U.card≤cap) := by
    ext U
    simp only [mem_filter,A]
    tauto
  rw [he]
  exact HH

#print axioms expected_surplus_lower
#print axioms capped_surplus_half
end Erdos983Intermediate.Growth
