module
public import problems.erdos_0983.lean.FiniteUpper
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

def samePairs (C : Finset ℕ) (g : ℕ→ℕ) : Finset (ℕ×ℕ) :=
  (C ×ˢ C).filter (fun z => z.1 ≠ z.2 ∧ g z.1 = g z.2)

def fiber (C : Finset ℕ) (g : ℕ→ℕ) (q : ℕ) : Finset ℕ :=
  C.filter (fun a => g a=q)

theorem mem_labels_of_mem {C : Finset ℕ} {g : ℕ→ℕ} {a : ℕ} (ha : a∈C) :
    g a∈C.image g := mem_image.mpr ⟨a,ha,rfl⟩

theorem fiber_card_pos {C : Finset ℕ} {g : ℕ→ℕ} {q : ℕ} (hq : q∈C.image g) :
    0 < (fiber C g q).card := by
  obtain ⟨a,ha,hag⟩ := mem_image.mp hq
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hag⟩⟩

theorem samePairs_fiber_card (C : Finset ℕ) (g : ℕ→ℕ) (q : ℕ) :
    ((samePairs C g).filter (fun z => g z.1=q)).card =
      (fiber C g q).card*((fiber C g q).card-1) := by
  classical
  have heq : (samePairs C g).filter (fun z => g z.1=q) =
      ((fiber C g q) ×ˢ (fiber C g q)).filter (fun z => z.1≠z.2) := by
    ext z
    simp only [samePairs,fiber,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hne,he⟩,hq⟩
      exact ⟨⟨⟨ha,hq⟩,⟨hb,he.symm.trans hq⟩⟩,hne⟩
    · rintro ⟨⟨⟨ha,hq⟩,⟨hb,hq'⟩⟩,hne⟩
      exact ⟨⟨⟨ha,hb⟩,hne,hq.trans hq'.symm⟩,hq⟩
  rw [heq]
  have H := Finset.card_filter_add_card_filter_not
    (s := (fiber C g q) ×ˢ (fiber C g q)) (p := fun z => z.1≠z.2)
  have heq' : ((fiber C g q) ×ˢ (fiber C g q)).filter (fun z => ¬z.1≠z.2) =
      (fiber C g q).image (fun a => (a,a)) := by
    ext z
    simp only [mem_filter,mem_product,not_ne_iff,mem_image]
    constructor
    · rintro ⟨⟨ha,hb⟩,he⟩
      exact ⟨z.1,ha,Prod.ext rfl he⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨ha,ha⟩,rfl⟩
  rw [heq',card_image_of_injective _ (fun a b h => congrArg Prod.fst h),card_product] at H
  rw [Nat.mul_sub_left_distrib,mul_one]
  omega

theorem samePairs_card (C : Finset ℕ) (g : ℕ→ℕ) :
    (samePairs C g).card = ∑ q ∈ C.image g, (fiber C g q).card*((fiber C g q).card-1) := by
  have H := card_eq_sum_card_fiberwise (s:=samePairs C g) (t:=C.image g)
    (f:=fun z => g z.1) (fun z hz => mem_labels_of_mem (mem_product.mp (mem_filter.mp hz).1).1)
  rw [H]
  apply sum_congr rfl
  intro q hq
  exact samePairs_fiber_card C g q

theorem card_eq_sum_fiber (C : Finset ℕ) (g : ℕ→ℕ) :
    C.card = ∑ q ∈ C.image g, (fiber C g q).card :=
  card_eq_sum_card_fiberwise (fun _a ha => mem_labels_of_mem ha)

theorem samePairs_lower (C : Finset ℕ) (g : ℕ→ℕ) (Q : Finset ℕ)
    (hg : ∀ a∈C, g a∈Q) (hlarge : 2*Q.card≤C.card) :
    C.card^2 ≤ 2*Q.card*(samePairs C g).card := by
  classical
  let L := C.image g
  let m := fun q => (fiber C g q).card
  have hm : ∀ q∈L, 0<m q := fun q hq => fiber_card_pos hq
  have hC : C.card=∑ q∈L,m q := card_eq_sum_fiber C g
  have hP : (samePairs C g).card=∑ q∈L,m q*(m q-1) := samePairs_card C g
  have hsq : ∑ q∈L,m q^2 = (samePairs C g).card+C.card := by
    rw [hC,hP,←sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    have H := hm q hq
    rw [Nat.mul_sub_left_distrib,mul_one,pow_two]
    have HM : m q ≤ m q*m q := by
      simpa using Nat.mul_le_mul_right (m q) H
    omega
  have hCauchy : C.card^2 ≤ L.card*∑ q∈L,m q^2 := by
    rw [hC]
    exact sq_sum_le_card_mul_sum_sq (s:=L) (f:=m)
  rw [hsq] at hCauchy
  have hL : L.card≤Q.card := card_le_card (image_subset_iff.mpr hg)
  have J := hCauchy.trans (Nat.mul_le_mul_right _ hL)
  have K : 2*Q.card*C.card ≤ C.card^2 := by
    simpa [pow_two,mul_assoc] using Nat.mul_le_mul_right C.card hlarge
  nlinarith only [J,K]


theorem witness_fibers {A C W U : Finset ℕ} (g : ℕ→ℕ) {n r : ℕ}
    (hA : A⊆Icc 1 n) (hC : C⊆A)
    (hs : ∀ a∈C, a.primeFactors⊆insert (g a) W)
    (hbudget : W.card+U.card≤r) (hrn : r≤n.primeCounting)
    (hcount : r<∑ q∈U,(fiber C g q).card) : Witness A r := by
  classical
  let B := C.filter (fun a => g a∈U)
  have hB : B⊆C := filter_subset _ _
  have hsum : B.card=∑ q∈U,(fiber C g q).card := by
    have H := card_eq_sum_card_fiberwise (s:=B) (t:=U) (f:=g)
      (fun a ha => (mem_filter.mp ha).2)
    rw [H]
    apply sum_congr rfl
    intro q hq
    congr 1
    ext a
    simp only [B,fiber,mem_filter]
    constructor
    · rintro ⟨⟨ha,_⟩,he⟩
      exact ⟨ha,he⟩
    · rintro ⟨ha,he⟩
      exact ⟨⟨ha,he.symm ▸ hq⟩,he⟩
  apply witness_of_small_cover hA (hB.trans hC) (hsum.symm ▸ hcount)
    ((card_union_le W U).trans hbudget) hrn
  intro a ha p hp
  rcases mem_insert.mp (hs a (hB ha) hp) with h|h
  · exact mem_union_right _ (h.symm ▸ (mem_filter.mp ha).2)
  · exact mem_union_left _ h

theorem witness_of_pair_count {A C W : Finset ℕ} (g : ℕ→ℕ) {n r : ℕ}
    (hA : A⊆Icc 1 n) (hC : C⊆A)
    (hs : ∀ a∈C, a.primeFactors⊆insert (g a) W)
    (hbudget : W.card+(r/2+1)≤r) (hrn : r≤n.primeCounting)
    (hpair : r*r<(samePairs C g).card) : Witness A r := by
  classical
  let L := C.image g
  let m := fun q => (fiber C g q).card
  let Q := L.filter (fun q => 2≤m q)
  by_cases Hbig : ∃ q∈L, r<m q
  · obtain ⟨q,hq,hb⟩ := Hbig
    exact witness_fibers (U:={q}) g hA hC hs (by simp; omega) hrn
      (by simpa [m] using hb)
  push Not at Hbig
  have hPQ : (samePairs C g).card = ∑ q∈Q,m q*(m q-1) := by
    rw [samePairs_card]
    change (∑ q∈L,m q*(m q-1))=_
    rw [← sum_filter_add_sum_filter_not L (fun q => 2≤m q)]
    change (∑ q∈Q,m q*(m q-1)) + _ = _
    have H : ∑ q∈L.filter (fun q => ¬2≤m q),m q*(m q-1)=0 := by
      apply sum_eq_zero
      intro q hq
      have h := (mem_filter.mp hq).2
      have he : m q-1=0 := by omega
      rw [he,mul_zero]
    rw [H,add_zero]
  have hbound : (samePairs C g).card≤r*(∑ q∈Q,m q) := by
    rw [hPQ,mul_sum]
    apply sum_le_sum
    intro q hq
    have H := Hbig q (mem_filter.mp hq).1
    exact (Nat.mul_le_mul_right _ H).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hsum : r<∑ q∈Q,m q := by
    by_contra! h
    exact (not_lt_of_ge (hbound.trans (Nat.mul_le_mul_left r h))) hpair
  let j := r/2+1
  by_cases hQ : j≤Q.card
  · obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq hQ
    apply witness_fibers (U:=U) g hA hC hs (by simpa [hUc,j] using hbudget) hrn
    change r<∑ q∈U,m q
    have H : 2*U.card≤∑ q∈U,m q := by
      calc
        _ = ∑ q∈U,(2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun q hq => (mem_filter.mp (hU hq)).2)
    rw [hUc] at H
    dsimp [j] at H
    omega
  · apply witness_fibers (U:=Q) g hA hC hs (by omega) hrn
    exact hsum


theorem repeated_pairs_square (C F : Finset ℕ) (g b : ℕ→ℕ)
    (hb : ∀ a∈C, b a∈F)
    (hinj : ∀ a∈C, ∀ a'∈C, g a=g a' → b a=b a' → a=a')
    {j : ℕ} (hj : 0<j) (hF : F.Nonempty)
    (hlarge : (C.image g).card+j*F.card^2≤C.card) :
    ∃ c∈F, ∃ d∈F, c≠d ∧ ∃ U : Finset ℕ, U.card=j ∧
      ∀ q∈U, (∃ a∈C, g a=q ∧ b a=c) ∧ (∃ a∈C, g a=q ∧ b a=d) := by
  classical
  let L := C.image g
  let anchor : ℕ→ℕ := fun q =>
    if hq : q∈L then Classical.choose (mem_image.mp hq) else 0
  have ha : ∀ q∈L, anchor q∈C ∧ g (anchor q)=q := by
    intro q hq
    simpa [anchor,hq] using Classical.choose_spec (mem_image.mp hq)
  let A0 := L.image anchor
  have hA0 : A0⊆C := by
    intro a h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (ha q hq).1
  have hAc : A0.card=L.card := by
    apply card_image_of_injOn
    intro q hq q' hq' he
    rw [←(ha q hq).2,←(ha q' hq').2,he]
  let V := C\A0
  have hV : V⊆C := sdiff_subset
  have hVc : j*F.card^2≤V.card := by
    have H := card_sdiff_of_subset hA0
    change V.card=C.card-A0.card at H
    rw [hAc] at H
    change L.card+j*F.card^2≤C.card at hlarge
    omega
  let pr := fun a => (b (anchor (g a)),b a)
  have hpr : ∀ a∈V, pr a∈F×ˢF := by
    intro a h
    exact mem_product.mpr ⟨hb _ (ha _ (mem_labels_of_mem (hV h))).1,hb a (hV h)⟩
  have hdiff : ∀ a∈V, (pr a).1≠(pr a).2 := by
    intro a h he
    have H := ha _ (mem_labels_of_mem (hV h))
    have J := hinj _ H.1 _ (hV h) H.2 he
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨g a,mem_labels_of_mem (hV h),J⟩)
  have hbig : ∃ xy∈F×ˢF, j≤(V.filter (fun a => pr a=xy)).card := by
    by_contra! hno
    have H := card_le_mul_card_image_of_maps_to hpr (j-1) (fun xy hxy => by
      have := hno xy hxy
      omega)
    rw [card_product,←pow_two] at H
    have H' : (j-1)*F.card^2<j*F.card^2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (card_pos.mpr hF))
    omega
  obtain ⟨xy,hxy,hxyc⟩ := hbig
  obtain ⟨V',hV',hV'c⟩ := exists_subset_card_eq hxyc
  have hV'V : V'⊆V := hV'.trans (filter_subset _ _)
  have hpr' : ∀ a∈V', pr a=xy := fun a h => (mem_filter.mp (hV' h)).2
  have hxyne : xy.1≠xy.2 := by
    obtain ⟨a,ha'⟩ := card_pos.mp (by omega : 0<V'.card)
    exact hpr' a ha' ▸ hdiff a (hV'V ha')
  let U := V'.image g
  have hUc : U.card=j := by
    rw [←hV'c]
    apply card_image_of_injOn
    intro a ha a' ha' he
    exact hinj _ (hV (hV'V ha)) _ (hV (hV'V ha')) he
      ((congrArg Prod.snd (hpr' a ha)).trans (congrArg Prod.snd (hpr' a' ha')).symm)
  refine ⟨xy.1,(mem_product.mp hxy).1,xy.2,(mem_product.mp hxy).2,hxyne,U,hUc,?_⟩
  intro q hq
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hq
  have haC := hV (hV'V ha')
  have H := ha _ (mem_labels_of_mem haC)
  exact ⟨⟨anchor (g a),H.1,H.2,congrArg Prod.fst (hpr' a ha')⟩,
    ⟨a,haC,rfl,congrArg Prod.snd (hpr' a ha')⟩⟩

theorem witness_of_high_pairs {A C F : Finset ℕ} (g b : ℕ→ℕ) {n r j u : ℕ}
    (hA : A⊆Icc 1 n) (hC : C⊆A)
    (hb : ∀ a∈C,b a∈F) (hF : F.Nonempty)
    (hinj : ∀ a∈C, ∀ a'∈C,g a=g a' → b a=b a' → a=a')
    (hs : ∀ a∈C,a.primeFactors⊆insert (g a) (b a).primeFactors)
    (hω : ∀ a∈C,(b a).primeFactors.card≤u)
    (hj : 0<j) (henough : r<2*j) (hbudget : j+2*u≤r)
    (hrn : r≤n.primeCounting)
    (hlarge : (C.image g).card+j*F.card^2≤C.card) : Witness A r := by
  classical
  obtain ⟨c,hc,d,hd,hcd,U,hUc,hq⟩ :=
    repeated_pairs_square C F g b hb hinj hj hF hlarge
  let C' := C.filter (fun a => b a=c ∨ b a=d)
  let W := c.primeFactors∪d.primeFactors
  have hC'C : C'⊆C := filter_subset _ _
  have hs' : ∀ a∈C',a.primeFactors⊆insert (g a) W := by
    intro a ha p hp
    rcases mem_insert.mp (hs a (hC'C ha) hp) with H|H
    · exact mem_insert.mpr (Or.inl H)
    · apply mem_insert.mpr
      right
      rcases (mem_filter.mp ha).2 with hc|hd
      · exact mem_union_left _ (hc ▸ H)
      · exact mem_union_right _ (hd ▸ H)
  have hW : W.card+U.card≤r := by
    obtain ⟨q,hqU⟩ := card_pos.mp (by omega : 0<U.card)
    obtain ⟨⟨a,ha,_,hac⟩,⟨a',ha',_,had⟩⟩ := hq q hqU
    have H := hω a ha
    have H' := hω a' ha'
    rw [hac] at H
    rw [had] at H'
    have hcard := card_union_le c.primeFactors d.primeFactors
    change W.card≤_ at hcard
    omega
  apply witness_fibers g hA (hC'C.trans hC) hs' hW hrn
  have H : 2*U.card≤∑ q∈U,(fiber C' g q).card := by
    calc
      _ = ∑ q∈U,(2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro q hqU
        obtain ⟨⟨a,ha,haq,hac⟩,⟨a',ha',ha'q,ha'd⟩⟩ := hq q hqU
        apply one_lt_card.mpr
        exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨ha,Or.inl hac⟩,haq⟩,
          a',mem_filter.mpr ⟨mem_filter.mpr ⟨ha',Or.inr ha'd⟩,ha'q⟩,
          fun he => hcd (hac.symm.trans ((congrArg b he).trans ha'd))⟩
  omega

end Erdos983Intermediate.Growth
