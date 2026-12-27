module

public import problems.balanced_beta_designs.lean.Invariant

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped BigOperators

theorem shell_le_inner {C : Family α} {R j : ℕ} (hj : j<R) (X : Finset α) :
    countShell C j X ≤ countInner C R X := by
  apply Finset.card_le_card
  intro B hB
  obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
  exact Finset.mem_filter.mpr ⟨hb,he ▸ hj⟩

theorem inner_eq_zero_iff {C : Family α} {R : ℕ} {X : Finset α} :
    countInner C R X=0 ↔ ∀ j<R, countShell C j X=0 := by
  constructor
  · intro h j hj; have := shell_le_inner (C:=C) hj X; omega
  · intro h
    rw [countInner_eq_sum]
    exact Finset.sum_eq_zero (fun j hj=>h j (Finset.mem_range.mp hj))

theorem inner_eq_one_signature {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {X : Finset α} (hX : X∈verts U k) {j : ℕ} (hj : j<R) (hc : 0<countShell C j X) :
    ∀ l<R, countShell C l X=if l=j then 1 else 0 := by
  have hci := at_most_one_inner h hX
  obtain ⟨B,hB⟩ := Finset.card_pos.mp hc
  have hBi : B∈C.filter (fun B=>dist X B<R) := by
    obtain ⟨hb,hBj⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hb,hBj ▸ hj⟩
  have heq : C.filter (fun B=>dist X B<R) = {B} := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (by simpa [countInner] using hci)
    exact Finset.singleton_subset_iff.mpr hBi
  intro l hl
  by_cases he : l=j
  · subst l
    rw [ite_eq_left rfl]
    have hb := shell_le_inner (C:=C) hj X
    omega
  · rw [ite_eq_right he]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro D hD
    obtain ⟨hDC,hDl⟩ := Finset.mem_filter.mp hD
    have hDi : D∈C.filter (fun B=>dist X B<R) := Finset.mem_filter.mpr ⟨hDC,hDl ▸ hl⟩
    rw [heq,Finset.mem_singleton] at hDi
    rw [hDi,(Finset.mem_filter.mp hB).2] at hDl
    exact he hDl.symm

private theorem card_filter_eq (C : Family α) (X : Finset α) :
    (C.filter (fun B=>B=X)).card = if X∈C then 1 else 0 := by
  by_cases h : X∈C
  · have H : C.filter (fun B=>B=X)={X} := by ext a; simp; rintro rfl; exact h
    rw [H,Finset.card_singleton,ite_eq_left h]
  · have H : C.filter (fun B=>B=X)=∅ := by ext a; simp; intro ha he; exact h (he ▸ ha)
    rw [H,Finset.card_empty,ite_eq_right h]

theorem count_zero_shell {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    {X : Finset α} (hX : X∈verts U k) : countShell C 0 X = if X∈C then 1 else 0 := by
  have H : C.filter (fun B=>dist X B=0) = C.filter (fun B=>B=X) := by
    apply Finset.filter_congr
    intro B hB
    rw [dist_eq_zero ((mem_verts.mp hX).2.trans (mem_verts.mp (h.2.1 hB)).2.symm),eq_comm]
  rw [countShell,H,card_filter_eq]

theorem complement_vertex {U : Finset α} {k : ℕ} (hU : U.card=2*k) {X : Finset α}
    (hX : X∈verts U k) : U\X∈verts U k := by
  exact mem_verts.mpr ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset (mem_verts.mp hX).1,hU,(mem_verts.mp hX).2]; omega⟩

theorem complement_invol {U X : Finset α} (hX : X⊆U) : U\(U\X)=X := by
  ext a
  simp only [Finset.mem_sdiff]
  tauto

theorem complement_dist {U X Y : Finset α} (_hX : X⊆U) (hY : Y⊆U) :
    dist (U\X) (U\Y) = dist Y X := by
  unfold dist
  congr 1
  ext a
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro h; exact ⟨⟨hY h.1,h.2⟩,by tauto⟩

theorem count_opposite_shell {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) {X : Finset α} (hX : X∈verts U k) :
    countShell C k X = if U\X∈C then 1 else 0 := by
  have hcf : (U\X).card=k := (mem_verts.mp (complement_vertex h.1 hX)).2
  have H : C.filter (fun B=>dist X B=k) = C.filter (fun B=>B=U\X) := by
    apply Finset.filter_congr
    intro B hB
    have hBv := h.2.1 hB
    have hbc := (mem_verts.mp hBv).2
    have hi := dist_inter X B
    rw [(mem_verts.mp hX).2] at hi
    constructor
    · intro hd
      have he : (X∩B).card=0 := by omega
      have hdis : Disjoint X B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp he)
      apply Finset.eq_of_subset_of_card_le _ (by omega)
      rw [Finset.subset_sdiff]; exact ⟨(mem_verts.mp hBv).1,hdis.symm⟩
    · rintro rfl
      have hdis : Disjoint X (U\X) := by rw [Finset.disjoint_left]; intro a ha hb; exact (Finset.mem_sdiff.mp hb).2 ha
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdis,Finset.card_empty] at hi
      omega
  rw [countShell,H,card_filter_eq]

theorem A_F_nonneg {U : Finset α} {k} {C : Family α} (j : ℕ) (X : Finset α) :
    0≤F U k C j X := by unfold F; split_ifs <;> positivity

theorem inner_same_neighbor {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hk : R≤k) {X : Finset α} (hX : X∈verts U k) {j : ℕ} (hj : j<R) (hj0 : 0<j)
    (hc : 0<countShell C j X) : ∃ Y∈shell U k X 1, ∀ l<R, countShell C l X=countShell C l Y := by
  have hpos : 0 < A U k (F U k C j) X := by
    rw [A_F h.1 h.2.1 j]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ite_eq_right (Nat.ne_of_gt hj0)]
    have h1 := A_F_nonneg (U:=U) (k:=k) (C:=C) (j+1) X
    have h3 := A_F_nonneg (U:=U) (k:=k) (C:=C) (j-1) X
    have h2 : 0<F U k C j X := by simp [F,hX,hc]
    have hjp : (0:ℚ)<j := by exact_mod_cast hj0
    have hkp : (0:ℚ)<(k-j:ℕ) := by exact_mod_cast (show 0<k-j by omega)
    positivity
  have hex : ∃ Y∈shell U k X 1, 0<countShell C j Y := by
    by_contra! hn
    rw [A_apply,ite_eq_left hX] at hpos
    have hz : ∀ Y∈shell U k X 1, F U k C j Y=0 := by
      intro Y hY
      have hy := (Finset.mem_filter.mp hY).1
      have hc0 : countShell C j Y=0 := by have := hn Y hY; omega
      simp [F,hy,hc0]
    rw [Finset.sum_eq_zero hz] at hpos; exact (lt_irrefl 0 hpos)
  obtain ⟨Y,hY,hy⟩ := hex
  refine ⟨Y,hY,?_⟩
  intro l hl
  rw [inner_eq_one_signature h hX hj hc l hl,inner_eq_one_signature h (Finset.mem_filter.mp hY).1 hj hy l hl]

def Outer (U : Finset α) (k : ℕ) (C : Family α) (R : ℕ) : Fn α :=
  one U k - ∑ j∈Finset.range R, F U k C j

theorem Outer_apply {U : Finset α} {k R : ℕ} {C : Family α} {X : Finset α} (hX : X∈verts U k) :
    Outer U k C R X = 1-(countInner C R X:ℚ) := by
  simp only [Outer,Pi.sub_apply,one,hX,ite_true]; rw [F_sum_apply hX]

theorem A_outer_value {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R≤k) {X : Finset α} (hX : X∈verts U k) (hc : countInner C R X=0) :
    A U k (Outer U k C R) X = (k:ℚ)^2-(k:ℚ)*R := by
  have hzero (l : ℕ) (hl : l<R) : F U k C l X=0 := by
    rw [F,ite_eq_left hX,(inner_eq_zero_iff.mp hc l hl)]; simp
  have hb : (R:ℚ)*F U k C R X=k := by
    rw [F,ite_eq_left hX]
    have H := beta_deletion_identity hk h hX
    simp [hc] at H
    exact_mod_cast H.symm
  have hAF (j : ℕ) (hj : j<R) : A U k (F U k C j) X =
      if j=R-1 then (R:ℚ)^2*F U k C R X else 0 := by
    rw [A_F h.1 h.2.1 j]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hzero _ hj,mul_zero,add_zero]
    have hlast : (if j=0 then (0:Fn α) else ((k-(j-1):ℕ):ℚ)^2 • F U k C (j-1)) X=0 := by
      split_ifs with hj0
      · rfl
      · simp [Pi.smul_apply, hzero _ (by omega : j-1<R)]
    rw [hlast,add_zero]
    by_cases he : j=R-1
    · have hje : j+1=R := by omega
      rw [ite_eq_left he, hje]
    · have hjlt : j+1<R := by omega
      rw [ite_eq_right he,hzero _ hjlt,mul_zero]
  rw [Outer,map_sub,map_sum,A_one h.1]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one,hX,ite_true,mul_one,Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun j hj=>hAF j (Finset.mem_range.mp hj))]
  simp only [Finset.sum_ite_eq',Finset.mem_range,show R-1<R by omega,ite_true]
  have hmul : (R:ℚ)^2*F U k C R X=(k:ℚ)*R := by
    rw [pow_two,mul_assoc,hb,mul_comm]
  rw [hmul]

theorem outer_same_neighbor {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R<k) {X : Finset α} (hX : X∈verts U k) (hc : countInner C R X=0) :
    ∃ Y∈shell U k X 1, ∀ l<R, countShell C l X=countShell C l Y := by
  have hP : 0<A U k (Outer U k C R) X := by
    rw [A_outer_value h hR hk.le hX hc]
    have hk' : (R:ℚ)<k := by exact_mod_cast hk
    have hkp : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
    rw [show (k:ℚ)^2-(k:ℚ)*R=(k:ℚ)*((k:ℚ)-R) by ring]
    positivity
  have hex : ∃ Y∈shell U k X 1, countInner C R Y=0 := by
    by_contra! hn
    rw [A_apply,ite_eq_left hX] at hP
    have hz : ∀ Y∈shell U k X 1, Outer U k C R Y=0 := by
      intro Y hY
      have hv := (Finset.mem_filter.mp hY).1
      have hb := at_most_one_inner h hv
      have he : countInner C R Y=1 := by have := hn Y hY; omega
      rw [Outer_apply hv,he]; norm_num
    rw [Finset.sum_eq_zero hz] at hP; exact lt_irrefl 0 hP
  obtain ⟨Y,hY,hcY⟩ := hex
  exact ⟨Y,hY,fun l hl=>(inner_eq_zero_iff.mp hc l hl).trans (inner_eq_zero_iff.mp hcY l hl).symm⟩

theorem noncentre_same_neighbor {U : Finset α} {k R : ℕ} {C : Family α} (h : Beta U k R C)
    (hR : 0<R) (hk : R<k) {X : Finset α} (hX : X∈verts U k) (hn : X∉C) :
    ∃ Y∈shell U k X 1, ∀ l<R, countShell C l X=countShell C l Y := by
  by_cases hc : countInner C R X=0
  · exact outer_same_neighbor h hR hk hX hc
  · obtain ⟨B,hB⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    let j := dist X B
    have hj : j<R := (Finset.mem_filter.mp hB).2
    have hjpos : 0<j := by
      by_contra! h0
      have he := (dist_eq_zero ((mem_verts.mp hX).2.trans (mem_verts.mp (h.2.1 (Finset.mem_filter.mp hB).1)).2.symm)).mp (by omega : j=0)
      exact hn (he ▸ (Finset.mem_filter.mp hB).1)
    have hjhit : 0<countShell C j X := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1,rfl⟩⟩
    exact inner_same_neighbor h hk.le hX hj hjpos hjhit

theorem complement_closed {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R<k) (h : Beta U k R C) : ComplementClosed U C := by
  intro B hB
  let X := U\B
  have hBv := h.2.1 hB
  have hX := complement_vertex h.1 hBv
  have hinv := complement_invol (mem_verts.mp hBv).1
  change X∈C
  by_contra hn
  obtain ⟨Y,hY,hsig⟩ := noncentre_same_neighbor h hR hk hX hn
  obtain ⟨hYv,hXY⟩ := Finset.mem_filter.mp hY
  have he := same_inner_same_F hR hk.le h hX hYv hsig k
  simp only [F,hX,hYv,ite_true] at he
  have he' : countShell C k X = countShell C k Y := by exact_mod_cast he
  rw [count_opposite_shell h hX,count_opposite_shell h hYv,show U\X=B from hinv,ite_eq_left hB] at he'
  have hYC : U\Y∈C := by by_contra hc; rw [ite_eq_right hc] at he'; omega
  have hd : dist B (U\Y)=1 := by
    rw [←show U\X=B from hinv,complement_dist (mem_verts.mp hX).1 (mem_verts.mp hYv).1,
      dist_symm ((mem_verts.mp hYv).2.trans (mem_verts.mp hX).2.symm),hXY]
  have hne : B≠U\Y := by intro he; simp [he,dist] at hd
  have hsep := h.2.2.1 B hB (U\Y) hYC hne
  omega

theorem beta_to_nontrivial_perfect_odd {U : Finset α} {k R : ℕ} {C : Family α}
    (hR : 0<R) (hk : R<k) (h : Beta U k R C) (hn : Nontrivial C) {p : α} (hp : p∈U) :
    PerfectOdd (U.erase p) (k-1) R (puncture p C) ∧ 2≤(puncture p C).card :=
  ⟨beta_puncture_perfect hR (by omega) h hp (complement_closed hR hk h),
    puncture_nontrivial h hp (complement_closed hR hk h) hn⟩

end BalancedBeta
