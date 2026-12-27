module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic
public import problems.balanced_beta_designs.lean.Puncture

@[expose] public section
namespace BalancedBeta
open scoped Classical BigOperators
variable {α : Type*} [DecidableEq α]

/-- A literal t-(v,b,1) design, with distinct blocks. -/
def Steiner (U : Finset α) (t b : ℕ) (C : Family α) : Prop :=
  C ⊆ verts U b ∧ ∀ X ∈ verts U t, ∃! B, B∈C ∧ X⊆B

/-- Number of t-sets extending T; every such t-set is covered by one block. -/
theorem steiner_count {U T : Finset α} {t b : ℕ} {C : Family α}
    (h : Steiner U t b C) (hTU : T⊆U) (hT : T.card≤t) :
    (U.card-T.card).choose (t-T.card) =
      (C.filter (fun B => T⊆B)).card * (b-T.card).choose (t-T.card) := by
  classical
  let E := (U\T).powersetCard (t-T.card)
  let D := C.filter (fun B => T⊆B)
  let P := D.sigma (fun B => (B\T).powersetCard (t-T.card))
  have hd : P.card = D.card * (b-T.card).choose (t-T.card) := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ B∈D, (b-T.card).choose (t-T.card) := by
        apply Finset.sum_congr rfl
        intro B hB
        obtain ⟨hBC,hTB⟩ := Finset.mem_filter.mp hB
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTB,
          (mem_verts.mp (h.1 hBC)).2]
      _ = _ := by simp
  have hE : E.card = (U.card-T.card).choose (t-T.card) := by
    simp [E,Finset.card_sdiff_of_subset hTU,Finset.card_powersetCard]
  rw [← hE,← hd]
  symm
  apply Finset.card_bij (fun z hz => z.2)
  · intro z hz
    obtain ⟨hB,hS⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hBC,hTB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hsub,hcar⟩ := Finset.mem_powersetCard.mp hS
    refine Finset.mem_powersetCard.mpr ⟨?_,hcar⟩
    intro x hx
    obtain ⟨hxB,hxT⟩ := Finset.mem_sdiff.mp (hsub hx)
    exact Finset.mem_sdiff.mpr ⟨(mem_verts.mp (h.1 hBC)).1 hxB,hxT⟩
  · intro z hz w hw he
    obtain ⟨hB,hS⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hB',hS'⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hBC,hTB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBC',hTB'⟩ := Finset.mem_filter.mp hB'
    obtain ⟨hSB,hSc⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hSB',_⟩ := Finset.mem_powersetCard.mp hS'
    have hX : T∪z.2 ∈ verts U t := by
      apply mem_verts.mpr
      refine ⟨Finset.union_subset hTU (hSB.trans (Finset.sdiff_subset.trans (mem_verts.mp (h.1 hBC)).1)),?_⟩
      rw [Finset.card_union_of_disjoint]
      · omega
      · exact Finset.disjoint_of_subset_right hSB Finset.disjoint_sdiff
    obtain ⟨A,hA,huniq⟩ := h.2 _ hX
    have hb1 := huniq z.1 ⟨hBC,Finset.union_subset hTB (hSB.trans Finset.sdiff_subset)⟩
    have hb2 := huniq w.1 ⟨hBC',Finset.union_subset hTB' (he.symm ▸ hSB'.trans Finset.sdiff_subset)⟩
    exact Sigma.ext (hb1.trans hb2.symm) (heq_of_eq he)
  · intro S hS
    obtain ⟨hSU,hSc⟩ := Finset.mem_powersetCard.mp hS
    have hX : T∪S ∈ verts U t := by
      apply mem_verts.mpr
      refine ⟨Finset.union_subset hTU (hSU.trans Finset.sdiff_subset),?_⟩
      rw [Finset.card_union_of_disjoint]
      · omega
      · exact Finset.disjoint_of_subset_right hSU Finset.disjoint_sdiff
    obtain ⟨B,hB,_⟩ := h.2 _ hX
    refine ⟨⟨B,S⟩,Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hB.1,Finset.subset_union_left.trans hB.2⟩,?_⟩,rfl⟩
    refine Finset.mem_powersetCard.mpr ⟨?_,hSc⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hB.2 (Finset.mem_union_right T hx),(Finset.mem_sdiff.mp (hSU hx)).2⟩

/-- All standard Steiner parameter divisibilities. -/
theorem steiner_divisibility {U : Finset α} {t b : ℕ} {C : Family α}
    (h : Steiner U t b C) (htb : t≤b) (hb : b≤U.card) {j : ℕ} (hj : j≤t) :
    (b-t+j).choose j ∣ (U.card-t+j).choose j := by
  classical
  obtain ⟨T,hT⟩ := Finset.exists_subset_card_eq (s := U) (n := t-j) (by omega)
  obtain ⟨hs,hc⟩ := hT
  have H := steiner_count h hs (by omega)
  rw [hc,show U.card-(t-j)=U.card-t+j by omega, show t-(t-j)=j by omega,
    show b-(t-j)=b-t+j by omega] at H
  exact ⟨_,H.trans (Nat.mul_comm _ _)⟩

/-- A directly counted Fisher-type parameter constraint for t≥2 and v>b. -/
theorem steiner_fisher {U : Finset α} {t b : ℕ} {C : Family α}
    (h : Steiner U t b C) (ht : 2≤t) (htb : t≤b) (hb : b<U.card) :
    (b-t+2)*(b-t+1)+1 ≤ U.card-t+2 := by
  classical
  obtain ⟨X,hXU,hXc⟩ := Finset.exists_subset_card_eq (s := U) (n := t) (by omega)
  obtain ⟨B,hB,_⟩ := h.2 X (mem_verts.mpr ⟨hXU,hXc⟩)
  obtain ⟨hBU,hBc⟩ := mem_verts.mp (h.1 hB.1)
  obtain ⟨T,hTB,hTc⟩ := Finset.exists_subset_card_eq (s := B) (n := t-2) (by omega)
  have hBT := Finset.card_sdiff_of_subset hTB
  have hn : (U\B).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hBU,hBc];omega)
  obtain ⟨y,hy⟩ := hn
  have hyB := (Finset.mem_sdiff.mp hy).2
  have hyU := (Finset.mem_sdiff.mp hy).1
  have hyT : y∉T := fun hh => hyB (hTB hh)
  have hTY : (insert y T).card=t-1 := by rw [Finset.card_insert_of_notMem hyT,hTc]; omega
  have hTU : insert y T ⊆ U := Finset.insert_subset_iff.mpr ⟨hyU,hTB.trans hBU⟩
  let D := C.filter (fun D => insert y T⊆D)
  have hCnt := steiner_count h hTU (by omega : (insert y T).card≤t)
  rw [hTY,show t-(t-1)=1 by omega,Nat.choose_one_right,Nat.choose_one_right] at hCnt
  change U.card-(t-1) = D.card * (b-(t-1)) at hCnt
  have hD (x : ↥(B\T)) : ∃! E, E ∈ D ∧ x.1∈E := by
    have hxB := (Finset.mem_sdiff.mp x.2).1
    have hxT := (Finset.mem_sdiff.mp x.2).2
    have hxY : x.1∉insert y T := by simp [hxT,show x.1≠y from fun hh => hyB (hh ▸ hxB)]
    have hx : insert x.1 (insert y T) ∈ verts U t := by
      refine mem_verts.mpr ⟨Finset.insert_subset_iff.mpr ⟨hBU hxB,hTU⟩,?_⟩
      rw [Finset.card_insert_of_notMem hxY,hTY]; omega
    obtain ⟨E,hE,huniq⟩ := h.2 _ hx
    simpa [D,Finset.mem_filter,Finset.insert_subset_iff,and_assoc,and_comm,and_left_comm] using
      (show ∃! E, E∈C ∧ insert x.1 (insert y T)⊆E from ⟨E,hE,huniq⟩)
  let f (x : ↥(B\T)) := Classical.choose (hD x)
  have hf (x : ↥(B\T)) : f x∈D ∧ x.1∈f x := (Classical.choose_spec (hD x)).1
  have hinj : Function.Injective f := by
    intro x z hh
    by_contra! hne
    have hxz : x.1≠z.1 := fun he => hne (Subtype.ext he)
    have hxB := (Finset.mem_sdiff.mp x.2).1
    have hzB := (Finset.mem_sdiff.mp z.2).1
    have hxT := (Finset.mem_sdiff.mp x.2).2
    have hzT := (Finset.mem_sdiff.mp z.2).2
    let W := insert x.1 (insert z.1 T)
    have hW : W∈verts U t := by
      refine mem_verts.mpr ⟨?_,?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hBU hxB,Finset.insert_subset_iff.mpr ⟨hBU hzB,hTB.trans hBU⟩⟩
      · simp [W,Finset.card_insert_of_notMem, hxz,hxT,hzT,hTc]; omega
    have hWB : W⊆B := Finset.insert_subset_iff.mpr ⟨hxB,Finset.insert_subset_iff.mpr ⟨hzB,hTB⟩⟩
    obtain ⟨E,hE,huniq⟩ := h.2 W hW
    have hFE := Finset.mem_filter.mp (hf x).1
    have hWF : W⊆f x := Finset.insert_subset_iff.mpr ⟨(hf x).2,
      Finset.insert_subset_iff.mpr ⟨hh ▸ (hf z).2,Finset.subset_insert _ _ |>.trans hFE.2⟩⟩
    have he := (huniq B ⟨hB.1,hWB⟩).trans (huniq (f x) ⟨hFE.1,hWF⟩).symm
    exact hyB (he.symm ▸ hFE.2 (Finset.mem_insert_self _ _))
  have hcard : (B\T).card≤D.card := by
    let F : (B\T : Finset α) → D := fun x => ⟨f x,(hf x).1⟩
    have h := Fintype.card_le_of_injective F (fun a b hh => hinj (congrArg Subtype.val hh))
    simpa using h
  rw [hBc,hTc] at hBT
  have hc : b-t+2≤D.card := by omega
  have H := Nat.mul_le_mul_right (b-(t-1)) hc
  rw [←hCnt] at H
  rw [show b-(t-1)=b-t+1 by omega] at H
  omega

/-- For each cross profile, a unique codeword realizes the full separation and contains S. -/
theorem cross_cover {U A T S : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hA : A∈C) (hR : 0<R) (hk : 2*R<k)
    (hT : T⊆A) (ht : T.card=R+1) (hS : S⊆U\A) (hs : S.card=R) :
    ∃! B, B∈C ∧ dist A B=2*R ∧ T⊆A\B ∧ S⊆B\A := by
  obtain ⟨hAU,hAc⟩ := mem_verts.mp (h.2.1 hA)
  let X := (A\T) ∪ S
  have hdis : Disjoint (A\T) S := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    exact (Finset.mem_sdiff.mp (hS hxs)).2 (Finset.mem_sdiff.mp hx).1
  have hX : X∈verts U (k-1) := by
    apply mem_verts.mpr
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hAU) (hS.trans Finset.sdiff_subset),?_⟩
    rw [Finset.card_union_of_disjoint hdis,Finset.card_sdiff_of_subset hT,hAc,ht,hs];omega
  have hpart (B : Finset α) : (X∩B).card=((A\T)∩B).card+(S∩B).card := by
    have he : X∩B=((A\T)∩B)∪(S∩B) := by ext x; simp [X]; tauto
    rw [he,Finset.card_union_of_disjoint]
    exact hdis.mono Finset.inter_subset_left Finset.inter_subset_left
  have hcA : (X∩A).card=k-(R+1) := by
    rw [hpart,Finset.inter_eq_left.mpr Finset.sdiff_subset]
    have he : S∩A=∅ := Finset.disjoint_iff_inter_eq_empty.mp (by
      rw [Finset.disjoint_left]; intro x hxs hxA; exact (Finset.mem_sdiff.mp (hS hxs)).2 hxA)
    simp [he,Finset.card_sdiff_of_subset hT,hAc,ht]
  obtain ⟨B,hB,huniq⟩ := h.2.2.2 X hX
  have hBA : A≠B := fun he => by rw [←he,hcA] at hB; omega
  have hsep := h.2.2.1 A hA B hB.1 hBA
  have hI := dist_inter A B
  rw [hAc] at hI
  have hsub : (A\T)∩B ⊆ A∩B := by intro x hx; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1,(Finset.mem_inter.mp hx).2⟩
  have hcard := Finset.card_le_card hsub
  have hSle := Finset.card_le_card (Finset.inter_subset_left : S∩B⊆S)
  rw [hs] at hSle
  have hcov := hB.2
  rw [hpart] at hcov
  have hd : dist A B=2*R := by omega
  have heA : (A\T)∩B=A∩B := Finset.eq_of_subset_of_card_le hsub (by omega)
  have heS : S∩B=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hTB : T⊆A\B := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hT hx,?_⟩
    intro hxB
    have hh : x∈(A\T)∩B := heA ▸ Finset.mem_inter.mpr ⟨hT hx,hxB⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hh).1).2 hx
  have hSB : S⊆B\A := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.inter_eq_left.mp heS hx,(Finset.mem_sdiff.mp (hS hx)).2⟩
  refine ⟨B,⟨hB.1,hd,hTB,hSB⟩,?_⟩
  intro D hD
  apply huniq D
  refine ⟨hD.1,?_⟩
  have hIA := dist_inter A D
  rw [hAc,hD.2.1] at hIA
  have hID : (A\T)∩D=A∩D := by
    ext x; simp only [Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hxa,hxd⟩; exact ⟨⟨hxa,fun hxT => (Finset.mem_sdiff.mp (hD.2.2.1 hxT)).2 hxd⟩,hxd⟩
  rw [hpart,hID,Finset.inter_eq_left.mpr (hD.2.2.2.trans Finset.sdiff_subset),hs]
  omega

private theorem equal_dist {A B : Finset α} {k : ℕ} (hA : A.card=k) (hB : B.card=k) :
    (B\A).card=dist A B := (dist_symm (hB.trans hA.symm))

/-- Fix one T in A to obtain a Steiner system on the complement of A. -/
theorem embedded_out {U A T : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hA : A∈C) (hR : 0<R) (hk : 2*R<k)
    (hT : T⊆A) (ht : T.card=R+1) : ∃ D : Family α, Steiner (U\A) R (2*R) D := by
  obtain ⟨hAU,hAc⟩ := mem_verts.mp (h.2.1 hA)
  let D := (C.filter (fun B => dist A B=2*R ∧ T⊆A\B)).image (fun B => B\A)
  refine ⟨D,?_,?_⟩
  · intro E hE
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hBC,hBD,hTB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBU,hBc⟩ := mem_verts.mp (h.2.1 hBC)
    apply mem_verts.mpr
    refine ⟨?_,by rw [equal_dist hAc hBc,hBD]⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hBU (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  · intro S hS
    obtain ⟨hSS,hSc⟩ := mem_verts.mp hS
    obtain ⟨B,hB,hu⟩ := cross_cover h hA hR hk hT ht hSS hSc
    refine ⟨B\A,⟨Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB.1,hB.2.1,hB.2.2.1⟩,rfl⟩,hB.2.2.2⟩,?_⟩
    intro E hE
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hE.1
    obtain ⟨hFC,hFD,hFT⟩ := Finset.mem_filter.mp hF
    rw [hu F ⟨hFC,hFD,hFT,hE.2⟩]

/-- Fix one S outside A to obtain a Steiner system on A. -/
theorem embedded_in {U A S : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hA : A∈C) (hR : 0<R) (hk : 2*R<k)
    (hS : S⊆U\A) (hs : S.card=R) : ∃ D : Family α, Steiner A (R+1) (2*R) D := by
  obtain ⟨hAU,hAc⟩ := mem_verts.mp (h.2.1 hA)
  let D := (C.filter (fun B => dist A B=2*R ∧ S⊆B\A)).image (fun B => A\B)
  refine ⟨D,?_,?_⟩
  · intro E hE
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨hBC,hBD,hSB⟩ := Finset.mem_filter.mp hB
    exact mem_verts.mpr ⟨Finset.sdiff_subset,hBD⟩
  · intro T hT
    obtain ⟨hTT,hTc⟩ := mem_verts.mp hT
    obtain ⟨B,hB,hu⟩ := cross_cover h hA hR hk hTT hTc hS hs
    refine ⟨A\B,⟨Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB.1,hB.2.1,hB.2.2.2⟩,rfl⟩,hB.2.2.1⟩,?_⟩
    intro E hE
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hE.1
    obtain ⟨hFC,hFD,hFS⟩ := Finset.mem_filter.mp hF
    rw [hu F ⟨hFC,hFD,hE.2,hFS⟩]

/-- Strictly positive maximum intersection follows from a nondegenerate balanced cover. -/
theorem beta_nontrivial_of_lt {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hR : 0<R) (hk : 2*R<k) : Nontrivial C := by
  obtain ⟨X,hXU,hXc⟩ := Finset.exists_subset_card_eq (s := U) (n := k-1) (by rw [h.1];omega)
  obtain ⟨A,hA,_⟩ := h.2.2.2 X (mem_verts.mpr ⟨hXU,hXc⟩)
  obtain ⟨hAU,hAc⟩ := mem_verts.mp (h.2.1 hA.1)
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (s := A) (n := R+1) (by omega)
  have hc : (U\A).card=k := by rw [Finset.card_sdiff_of_subset hAU,h.1,hAc];omega
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq (s := U\A) (n := R) (by omega)
  obtain ⟨B,hB,_⟩ := cross_cover h hA.1 hR hk hT hTc hS hSc
  have hI := dist_inter A B
  rw [hAc,hB.2.1] at hI
  refine ⟨A,hA.1,B,hB.1,?_,by omega⟩
  intro he
  rw [←he] at hB
  have H := hB.2.1
  simp [dist] at H
  omega

/-- Both embedded Steiner systems imply all parameter divisibilities and the cutoff. -/
theorem beta_steiner_parameters {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hnt : Nontrivial C) (hR : 2≤R) :
    (∃ m, 2≤m ∧ k=R*((R+1)*m+2)) ∧ 2*R*(R+2)≤k ∧
      (∀ j≤R,(R+j).choose j ∣ (k-R+j).choose j) ∧
      ∀ j≤R+1,(R-1+j).choose j ∣ (k-R-1+j).choose j := by
  obtain ⟨A,hA,B,hB,hAB,hI⟩ := hnt
  obtain ⟨hAU,hAc⟩ := mem_verts.mp (h.2.1 hA)
  have hsep := h.2.2.1 A hA B hB hAB
  have hi := dist_inter A B
  rw [hAc] at hi
  have hk : 2*R<k := by omega
  have hc : (U\A).card=k := by rw [Finset.card_sdiff_of_subset hAU,h.1,hAc];omega
  obtain ⟨T,hT,hTc⟩ := Finset.exists_subset_card_eq (s := A) (n := R+1) (by omega)
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq (s := U\A) (n := R) (by omega)
  obtain ⟨D,hD⟩ := embedded_out h hA (by omega) hk hT hTc
  obtain ⟨E,hE⟩ := embedded_in h hA (by omega) hk hS hSc
  have hdout : ∀ j≤R,(R+j).choose j ∣ (k-R+j).choose j := by
    intro j hj
    have H := steiner_divisibility hD (by omega) (by rw [hc];omega) hj
    simpa [hc,show 2*R-R=R by omega] using H
  have hdin : ∀ j≤R+1,(R-1+j).choose j ∣ (k-R-1+j).choose j := by
    intro j hj
    have H := steiner_divisibility hE (by omega) (by rw [hAc];omega) hj
    simpa [hAc,show 2*R-(R+1)=R-1 by omega,show k-(R+1)=k-R-1 by omega] using H
  have hm1 := hdout 1 (by omega)
  have hm2 := hdin 1 (by omega)
  rw [Nat.choose_one_right,Nat.choose_one_right] at hm1 hm2
  have hRdvd : R∣k := by
    obtain ⟨z,hz⟩ := hm2
    refine ⟨z+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    rw [show R-1+1=R by omega] at hz
    omega
  have hR1dvd : R+1∣k+2 := by
    obtain ⟨z,hz⟩ := hm1
    refine ⟨z+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨u,hu⟩ := hRdvd
  obtain ⟨v,hv⟩ := hR1dvd
  have hdiff : u-2=(R+1)*(u-v) := by
    have hev : v≤u := by
      by_contra! hbad
      have H := Nat.mul_le_mul_right (R+1) hbad
      have H' : (R+1)*(u+1)≤(R+1)*v := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hu2 : 2≤u := by
      by_contra! hbad
      have H := Nat.mul_le_mul_left R (show u≤1 by omega)
      omega
    rw [Nat.mul_sub_left_distrib]
    have heq : (R+1)*u=(R+1)*v+(u-2) := by
      have hU : u-2+2=u := Nat.sub_add_cancel hu2
      nlinarith
    omega
  let m := u-v
  have hform : k=R*((R+1)*m+2) := by
    have hu2 : 2≤u := by
      by_contra! hbad
      have H := Nat.mul_le_mul_left R (show u≤1 by omega)
      omega
    rw [hu,show (R+1)*m+2=u by dsimp [m];omega]
  have hF := steiner_fisher hD (by omega) (by omega) (by rw [hc];omega)
  rw [hc,show 2*R-R+2=R+2 by omega,show 2*R-R+1=R+1 by omega] at hF
  have hm : 2≤m := by
    by_contra! H
    have hmul := Nat.mul_le_mul_left (R+1) (show m≤1 by omega)
    have hmul2 := Nat.mul_le_mul_left R (show (R+1)*m+2≤R+3 by omega)
    have hbound : k≤R*(R+3) := by omega
    have hF2 : (R+2)*(R+1)+R≤k+1 := by omega
    nlinarith
  refine ⟨⟨m,hm,hform⟩,?_,hdout,hdin⟩
  rw [hform]
  have H := Nat.mul_le_mul_left (R+1) hm
  have H' := Nat.mul_le_mul_left R (show (R+1)*2+2≤(R+1)*m+2 by omega)
  nlinarith

#print axioms steiner_count
#print axioms steiner_divisibility
#print axioms steiner_fisher
#print axioms cross_cover
#print axioms embedded_out
#print axioms embedded_in
#print axioms beta_nontrivial_of_lt
#print axioms beta_steiner_parameters
end BalancedBeta
