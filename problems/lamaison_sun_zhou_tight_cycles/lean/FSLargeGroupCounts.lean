module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePlanRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeCounts
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

def fsHC (P : FSLargePlan) : Finset ℕ := (range P.t).image P.activeClass

def fsBC (P : FSLargePlan) : Finset ℕ := (range P.t).image (fun b=>P.activeClass (P.t+b))

theorem fsLarge_active_inj (P : FSLargePlan) : Function.Injective P.activeClass := by
  intro a b h
  have H := congrArg P.activeIndex h
  rwa [fsLarge_active_index,fsLarge_active_index] at H

theorem fsHC_card (P : FSLargePlan) : (fsHC P).card=P.t := by
  unfold fsHC
  rw [card_image_of_injective _ (fsLarge_active_inj P),card_range]

theorem fsBC_card (P : FSLargePlan) : (fsBC P).card=P.t := by
  unfold fsBC
  rw [card_image_of_injective,card_range]
  intro a b h
  have H := fsLarge_active_inj P h
  omega

theorem fsHC_bound (P : FSLargePlan) {c : ℕ} (h : c∈fsHC P) : c<P.d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact fsLarge_active_bound P (by have := mem_range.mp ha;omega)

theorem fsBC_bound (P : FSLargePlan) {c : ℕ} (h : c∈fsBC P) : c<P.d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact fsLarge_active_bound P (by have := mem_range.mp ha;omega)

theorem fsLarge_group_H_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) : P.group c=3 ↔ c∈fsHC P := by
  constructor
  · intro h
    unfold FSLargePlan.group at h
    split_ifs at h with H1 H2 H3 H4 H5 H6 H7 <;> try omega
    obtain ⟨_,_,he⟩ := fsLarge_class_decomp P (by omega) hc
    refine mem_image.mpr ⟨P.activeIndex c,mem_range.mpr H5,?_⟩
    rw [H4] at he
    exact he
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [fsLarge_group_active,ite_eq_left (mem_range.mp ha)]

theorem fsLarge_group_B_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) : P.group c=4 ↔ c∈fsBC P := by
  constructor
  · intro h
    unfold FSLargePlan.group at h
    split_ifs at h with H1 H2 H3 H4 H5 H6 H7 <;> try omega
    obtain ⟨_,_,he⟩ := fsLarge_class_decomp P (by omega) hc
    refine mem_image.mpr ⟨P.activeIndex c-P.t,mem_range.mpr (by omega),?_⟩
    rw [show P.t+(P.activeIndex c-P.t)=P.activeIndex c by omega]
    rw [H4] at he
    exact he
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have H := mem_range.mp hb
    rw [fsLarge_group_active,ite_eq_right (by omega : ¬P.t+b<P.t),ite_eq_left (by omega : P.t+b<2*P.t)]

theorem fsLarge_group_M1_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) : P.group c=5 ↔ c=P.activeClass (2*P.t) := by
  constructor
  · intro h
    unfold FSLargePlan.group at h
    split_ifs at h with H1 H2 H3 H4 H5 H6 H7 <;> try omega
    obtain ⟨_,_,he⟩ := fsLarge_class_decomp P (by omega) hc
    rw [H7,H4] at he
    exact he.symm
  · rintro rfl
    rw [fsLarge_group_active,ite_eq_right (by omega : ¬2*P.t<P.t),ite_eq_right (lt_irrefl _),ite_eq_left rfl]

theorem fsLarge_group_M2_iff (P : FSLargePlan) {c : ℕ} (hc : c<P.d) : P.group c=6 ↔ c=P.activeClass (2*P.t+1) := by
  constructor
  · intro h
    unfold FSLargePlan.group at h
    split_ifs at h with H1 H2 H3 H4 H5 H6 H7 <;> try omega
    obtain ⟨ha,_,he⟩ := fsLarge_class_decomp P (by omega) hc
    have E : P.activeIndex c=2*P.t+1 := by omega
    rw [E,H4] at he
    exact he.symm
  · rintro rfl
    rw [fsLarge_group_active,ite_eq_right (by omega : ¬2*P.t+1<P.t),ite_eq_right (by omega : ¬2*P.t+1<2*P.t),ite_eq_right (by omega : 2*P.t+1≠2*P.t)]

theorem fsLarge_group_g1_iff (P : FSLargePlan) (c : ℕ) : P.group c=0 ↔ c<P.g1 := by
  unfold FSLargePlan.group FSLargePlan.gsum
  split_ifs <;> simp_all

theorem fsLarge_group_g2_iff (P : FSLargePlan) (c : ℕ) : P.group c=1 ↔ P.g1≤c ∧ c<P.g1+P.g2 := by
  unfold FSLargePlan.group FSLargePlan.gsum
  split_ifs <;> simp_all; omega

theorem fsLarge_group_g3_iff (P : FSLargePlan) (c : ℕ) : P.group c=2 ↔ P.g1+P.g2≤c ∧ c<P.gsum := by
  unfold FSLargePlan.group FSLargePlan.gsum
  split_ifs <;> simp_all <;> omega

theorem fsLarge_H_count (P : FSLargePlan) {K N : ℕ} (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N)
    (hd : 0<P.d) (i : Fin (P.d*N)) :
    ((edge (P.d*K) i).filter (fun x=>P.group (x.val%P.d)=3)).card=K*P.t := by
  have E : (edge (P.d*K) i).filter (fun x=>P.group (x.val%P.d)=3)=fsResidueSet P.d K N i (fsHC P) := by
    ext x
    simp only [fsResidueSet,mem_filter,fsLarge_group_H_iff P (Nat.mod_lt _ hd)]
  rw [E,fsResidueSet_card hN hKN hc i _ (fun _=>fsHC_bound P),fsHC_card]

theorem fsLarge_B_count (P : FSLargePlan) {K N : ℕ} (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N)
    (hd : 0<P.d) (i : Fin (P.d*N)) :
    ((edge (P.d*K) i).filter (fun x=>P.group (x.val%P.d)=4)).card=K*P.t := by
  have E : (edge (P.d*K) i).filter (fun x=>P.group (x.val%P.d)=4)=fsResidueSet P.d K N i (fsBC P) := by
    ext x
    simp only [fsResidueSet,mem_filter,fsLarge_group_B_iff P (Nat.mod_lt _ hd)]
  rw [E,fsResidueSet_card hN hKN hc i _ (fun _=>fsBC_bound P),fsBC_card]

end LSZTightCycles.GeneralCycle
