module

public import problems.oriented_distinct_weight_saturation.lean.main
public import problems.oriented_weighted_triangle_saturation.lean.weight_cases_and_cuts

/-! Weighted card rigidity extends the distinct-weight result to all prime tournament bases, through the classical prime-subtournament input described in the companion proof. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

omit [DecidableEq I] in
/-- Two equal-size directed cuts have equal labelled parts, even with arbitrary
arcs inside each part. -/
theorem weighted_source_sink_fixed (C D : WeightedCopy A Q w) (hA : Oriented A)
    (same : C.carrier = D.carrier) (a : I)
    (uniform : (∀ i, i ≠ a → Q a i) ∨ ∀ i, i ≠ a → Q i a) :
    C.part a = D.part a ∧ C.carrier \ C.part a = D.carrier \ D.part a := by
  classical
  have cap (E : WeightedCopy A Q w) : E.part a ∪ (E.carrier \ E.part a) = E.carrier := by
    ext x
    have := E.part_subset a (x := x)
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have cut (E : WeightedCopy A Q w) :
      ∀ x ∈ E.part a, ∀ y ∈ E.carrier \ E.part a,
      (∀ i, i ≠ a → Q a i) → A x y := by
    intro x hx y hy un
    obtain ⟨i,hi⟩ := E.mem_carrier.mp (Finset.mem_sdiff.mp hy).1
    have ne : i ≠ a := fun e => (Finset.mem_sdiff.mp hy).2 (e ▸ hi)
    exact (E.cross a i ne.symm x hx y hi).mpr (un i ne)
  have cut' (E : WeightedCopy A Q w) :
      ∀ x ∈ E.carrier \ E.part a, ∀ y ∈ E.part a,
      (∀ i, i ≠ a → Q i a) → A x y := by
    intro x hx y hy un
    obtain ⟨i,hi⟩ := E.mem_carrier.mp (Finset.mem_sdiff.mp hx).1
    have ne : i ≠ a := fun e => (Finset.mem_sdiff.mp hx).2 (e ▸ hi)
    exact (E.cross i a ne x hi y hy).mpr (un i ne)
  have sz : (C.part a).card = (D.part a).card := (C.size a).trans (D.size a).symm
  have cov := (cap C).trans (same.trans (cap D).symm)
  rcases uniform with un|un
  · exact directed_cut_rigid hA cov (fun x hx y hy => cut C x hx y hy un)
      (fun x hx y hy => cut D x hx y hy un) sz
  · have cov' : (C.carrier \ C.part a) ∪ C.part a = (D.carrier \ D.part a) ∪ D.part a := by
      rwa [Finset.union_comm _ (C.part a),Finset.union_comm _ (D.part a)]
    have sz' : (C.carrier \ C.part a).card = (D.carrier \ D.part a).card := by
      rw [Finset.card_sdiff_of_subset (C.part_subset a),Finset.card_sdiff_of_subset (D.part_subset a),same,sz]
    have eq := directed_cut_rigid hA cov' (fun x hx y hy => cut' C x hx y hy un)
      (fun x hx y hy => cut' D x hx y hy un) sz'
    exact ⟨eq.2,eq.1⟩

private theorem weighted_rest_carrier (E : WeightedCopy A Q w) (a : I) :
    E.carrier \ E.part a = (Finset.univ : Finset {i : I // i ≠ a}).biUnion (fun i => E.part i.val) := by
  classical
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨i,hi⟩ := E.mem_carrier.mp h
    exact ⟨⟨i,fun e => h' (e ▸ hi)⟩,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨E.part_subset _ hi,fun hh => i.2 (E.unique_part hi hh)⟩

private def weighted_drop (E : WeightedCopy A Q w) (a : I) :
    WeightedCopy A (fun i j : {i : I // i ≠ a} => Q i.val j.val) (fun i => w i.val) where
  part i := E.part i.val
  size i := E.size i.val
  disjoint i j e := E.disjoint i.val j.val (fun h => e (Subtype.ext h))
  cross i j e := E.cross i.val j.val (fun h => e (Subtype.ext h))

private theorem weighted_drop_carrier (E : WeightedCopy A Q w) (a : I) :
    (weighted_drop E a).carrier = E.carrier \ E.part a :=
  (weighted_rest_carrier E a).symm

/-- A prime quotient fixes a full weighted partition when all but one
class weights are distinct. The exceptional weight may coincide with one
ordinary weight; a tournament automorphism cannot exchange only two labels. -/
theorem weighted_prime_full_rigid (C D : WeightedCopy A Q w)
    (toc : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (special : I)
    (diff : ∀ i j, i ≠ special → j ≠ special → w i = w j → i = j)
    (same : C.carrier = D.carrier) : ∀ i, C.part i = D.part i := by
  classical
  let S := C.carrier
  have aC : S ⊆ C.carrier := Finset.Subset.rfl
  have aD : S ⊆ D.carrier := by simp [S,same]
  have surv (E : WeightedCopy A Q w) (H : S = E.carrier) (i : I) : E.Survives S i := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [E.size]; exact hw i : 0 < (E.part i).card)
    exact ⟨x,H.symm ▸ E.part_subset _ hx,hx⟩
  let P := C.partitionOn S aC (surv C rfl)
  let R := D.partitionOn S aD (surv D same)
  obtain ⟨e,he,hArc⟩ := P.label_equiv_of_iff R
    (fun x y => partition_rigid P R hp (prime_mixed hp hq))
  have part (i : I) : C.part i = D.part (e i) := by
    ext x
    constructor
    · intro hx
      let z : ↥S := ⟨x,C.part_subset i hx⟩
      have ez : P.label z = i := C.unique_part (C.indexOn_mem S aC z) hx
      have ez' : R.label z = e i := (he z).symm.trans (congrArg e ez)
      exact ez' ▸ D.indexOn_mem S aD z
    · intro hx
      let z : ↥S := ⟨x,by change x ∈ C.carrier; rw [same]; exact D.part_subset (e i) hx⟩
      have ez : R.label z = e i := D.unique_part (D.indexOn_mem S aD z) hx
      have ez' : P.label z = i := e.injective ((he z).trans ez)
      exact ez' ▸ C.indexOn_mem S aC z
  have ef : ∀ i, e i = i := tournament_aut_eq_id_of_support_two toc e hArc (i := special) (j := special) (by
    intro i hi hj
    have ww := congrArg Finset.card (part i)
    rw [C.size,D.size] at ww
    exact (diff i (e i) hi hj ww).symm)
  intro i
  simpa only [ef i] using part i

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

def TwinOutside (Q : I → I → Prop) (a b : I) : Prop :=
  ∀ c, c ≠ a → c ≠ b → (Q c a ↔ Q c b)

private def mergePart (C : WeightedCopy A Q w) (a b : I) (i : {j : I // j ≠ a}) :
    Finset V := if i.val = b then C.part b ∪ C.part a else C.part i.val

omit [Fintype I] in
private theorem mem_mergePart (C : WeightedCopy A Q w) (a b : I) (i : {j : I // j ≠ a}) (x : V) :
    x ∈ mergePart C a b i ↔ x ∈ C.part i.val ∨ (i.val = b ∧ x ∈ C.part a) := by
  classical
  by_cases e : i.val = b <;> simp [mergePart,e]

private def mergeTwin (C : WeightedCopy A Q w) (t : Tournament Q)
    (a b : I) (ab : a ≠ b) (twin : TwinOutside Q a b) :
    WeightedCopy A (fun i j : {i : I // i ≠ a} => Q i.val j.val)
      (fun i => if i.val = b then w b + w a else w i.val) where
  part := mergePart C a b
  size i := by
    unfold mergePart
    split
    · rw [Finset.card_union_of_disjoint (C.disjoint b a ab.symm),C.size,C.size]
    · exact C.size i.val
  disjoint i j e := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have ne : i.val ≠ j.val := fun e' => e (Subtype.ext e')
    rcases (mem_mergePart C a b i x).mp hx with h|⟨eq,h⟩ <;>
      rcases (mem_mergePart C a b j x).mp hy with h'|⟨eq',h'⟩
    · exact ne (C.unique_part h h')
    · exact i.2 (C.unique_part h h')
    · exact j.2 (C.unique_part h' h)
    · exact ne (eq.trans eq'.symm)
  cross i j e x hx y hy := by
    have ne : i.val ≠ j.val := fun e' => e (Subtype.ext e')
    rcases (mem_mergePart C a b i x).mp hx with h|⟨eq,h⟩ <;>
      rcases (mem_mergePart C a b j y).mp hy with h'|⟨eq',h'⟩
    · exact C.cross _ _ ne _ h _ h'
    · exact (C.cross _ _ i.2 _ h _ h').trans
        ((twin _ i.2 (fun eq => ne (eq.trans eq'.symm))).trans
          (by rw [eq']))
    · have eqn : j.val ≠ b := fun eq' => ne (eq.trans eq'.symm)
      have sim : Q a j.val ↔ Q b j.val := by
        have h1 : Q a j.val ↔ ¬ Q j.val a :=
          ⟨t.1.2 _ _,fun hn => (t.2 _ _ j.2.symm).resolve_right hn⟩
        have h2 : Q b j.val ↔ ¬ Q j.val b :=
          ⟨t.1.2 _ _,fun hn => (t.2 _ _ eqn.symm).resolve_right hn⟩
        exact h1.trans ((not_congr (twin _ j.2 eqn)).trans h2.symm)
      exact (C.cross _ _ j.2.symm _ h _ h').trans (by rwa [eq])
    · exact (ne (eq.trans eq'.symm)).elim

private theorem mergeTwin_carrier (C : WeightedCopy A Q w) (t : Tournament Q)
    (a b : I) (ab : a ≠ b) (twin : TwinOutside Q a b) :
    (mergeTwin C t a b ab twin).carrier = C.carrier := by
  classical
  let D := mergeTwin C t a b ab twin
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := D.mem_carrier.mp h
    rcases (mem_mergePart C a b i x).mp hi with hx|⟨_,hx⟩
    · exact C.part_subset _ hx
    · exact C.part_subset _ hx
  · intro h
    obtain ⟨i,hi⟩ := C.mem_carrier.mp h
    by_cases e : i = a
    · exact D.mem_carrier.mpr
        ⟨⟨b,ab.symm⟩,(mem_mergePart C a b ⟨b,ab.symm⟩ x).mpr (Or.inr ⟨rfl,e ▸ hi⟩)⟩
    · exact D.mem_carrier.mpr ⟨⟨i,e⟩,(mem_mergePart C a b ⟨i,e⟩ x).mpr (Or.inl hi)⟩

private theorem weighted_twin_full_rigid (C D : WeightedCopy A Q w) (hA : Oriented A)
    (hQ : Tournament Q) (hw : ∀ i, 0 < w i) (diff : Function.Injective w)
    (same : C.carrier = D.carrier) (a b : I) (ab : a ≠ b) (twin : TwinOutside Q a b)
    (prime : IsPrime (fun i j : {i : I // i ≠ a} => Q i.val j.val))
    (hq : 3 ≤ Fintype.card {i : I // i ≠ a}) : ∀ i, C.part i = D.part i := by
  classical
  let P := mergeTwin C hQ a b ab twin
  let R := mergeTwin D hQ a b ab twin
  have toc : Tournament (fun i j : {i : I // i ≠ a} => Q i.val j.val) :=
    ⟨⟨fun i => hQ.1.1 i.val,fun i j => hQ.1.2 i.val j.val⟩,
      fun i j ne => hQ.2 i.val j.val (fun he => ne (Subtype.ext he))⟩
  let sp : {i : I // i ≠ a} := ⟨b,ab.symm⟩
  have eq := weighted_prime_full_rigid P R toc prime hq
    (by intro i; change 0 < (if i.val = b then w b + w a else w i.val)
        split <;> have := hw i.val <;> have := hw b <;> omega)
    sp (by
      intro i j hi hj H
      have ei : i.val ≠ b := fun e => hi (Subtype.ext e)
      have ej : j.val ≠ b := fun e => hj (Subtype.ext e)
      apply Subtype.ext
      apply diff
      simpa [ei,ej] using H)
    ((mergeTwin_carrier C hQ a b ab twin).trans (same.trans
      (mergeTwin_carrier D hQ a b ab twin).symm))
  have cov : C.part b ∪ C.part a = D.part b ∪ D.part a := by
    have hh := eq sp
    change mergePart C a b sp = mergePart D a b sp at hh
    simpa [mergePart,sp] using hh
  have fin : C.part a = D.part a ∧ C.part b = D.part b := by
    rcases hQ.2 a b ab with arc|arc
    · exact directed_cut_rigid hA (by simpa only [Finset.union_comm] using cov)
        (fun x hx y hy => (C.cross a b ab x hx y hy).mpr arc)
        (fun x hx y hy => (D.cross a b ab x hx y hy).mpr arc)
        ((C.size a).trans (D.size a).symm)
    · have h := directed_cut_rigid hA cov
        (fun x hx y hy => (C.cross b a ab.symm x hx y hy).mpr arc)
        (fun x hx y hy => (D.cross b a ab.symm x hx y hy).mpr arc)
        ((C.size b).trans (D.size b).symm)
      exact ⟨h.2,h.1⟩
  intro i
  by_cases ia : i = a
  · simpa only [ia] using fin.1
  by_cases ib : i = b
  · simpa only [ib] using fin.2
  have h := eq ⟨i,ia⟩
  change mergePart C a b ⟨i,ia⟩ = mergePart D a b ⟨i,ia⟩ at h
  simpa [mergePart,ib] using h

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

def HasPrimeOneDeletion (Q : I → I → Prop) : Prop :=
  ∃ a : I, 3 ≤ Fintype.card {i : I // i ≠ a} ∧
    IsPrime (fun i j : {i : I // i ≠ a} => Q i.val j.val)

/-- Elementary structure of a decomposable one-point extension of a prime
tournament: the added point is outside-uniform or twins an old point. -/
theorem one_extension_shape (hQ : Tournament Q) (a : I)
    (hp : IsPrime (fun i j : {i : I // i ≠ a} => Q i.val j.val)) :
    IsPrime Q ∨ ((∀ i, i ≠ a → Q a i) ∨ ∀ i, i ≠ a → Q i a) ∨
      ∃ b, a ≠ b ∧ TwinOutside Q a b := by
  classical
  by_cases qp : IsPrime Q
  · exact Or.inl qp
  right
  unfold IsPrime at qp
  push Not at qp
  obtain ⟨M,modM,notSmall,notAll⟩ := qp
  let T := {i : {i : I // i ≠ a} | i.val ∈ M}
  have modT : IsModule (fun i j : {i : I // i ≠ a} => Q i.val j.val) T :=
    fun k hk x hx y hy => modM k.val hk x.val hx y.val hy
  rcases hp T modT with small | all
  · right
    have ha : a ∈ M := by
      by_contra no
      obtain ⟨x,hx,y,hy,ne⟩ := notSmall
      apply ne
      have ex : x ≠ a := fun e => no (e ▸ hx)
      have ey : y ≠ a := fun e => no (e ▸ hy)
      exact congrArg Subtype.val
        (small (show (⟨x,ex⟩ : {i : I // i ≠ a}) ∈ T from hx)
          (show (⟨y,ey⟩ : {i : I // i ≠ a}) ∈ T from hy))
    have some : ∃ b ∈ M, b ≠ a := by
      by_contra! no
      obtain ⟨x,hx,y,hy,ne⟩ := notSmall
      exact ne ((no _ hx).trans (no _ hy).symm)
    obtain ⟨b,hb,ne⟩ := some
    refine ⟨b,ne.symm,?_⟩
    intro c ca cb
    have cc : c ∉ M := by
      intro hc
      exact cb (congrArg Subtype.val
        (small (show (⟨c,ca⟩ : {i : I // i ≠ a}) ∈ T from hc)
          (show (⟨b,ne⟩ : {i : I // i ≠ a}) ∈ T from hb)))
    exact modM c cc a ha b hb
  · left
    have keep (i : I) (hn : i ≠ a) : i ∈ M :=
      show (⟨i,hn⟩ : {i : I // i ≠ a}) ∈ T by rw [all]; exact Set.mem_univ _
    have ha : a ∉ M := by
      intro he
      apply notAll
      apply Set.eq_univ_of_forall
      intro x
      by_cases e : x = a
      · exact e.symm ▸ he
      · exact keep x e
    by_cases some : ∃ i, i ≠ a ∧ Q a i
    · obtain ⟨i,h,ar⟩ := some
      exact Or.inl (fun j hj => (modM a ha i (keep i h) j (keep j hj)).mp ar)
    · exact Or.inr fun i hi => (hQ.2 a i hi.symm).resolve_left (fun e => some ⟨i,hi,e⟩)

/-- The card has two vertices, is itself prime of ordinary order, or contains
a prime subcard on at least three vertices after one more deletion. -/
def RigidCardShape (Q : I → I → Prop) : Prop :=
  Fintype.card I = 2 ∨ (3 ≤ Fintype.card I ∧ IsPrime Q) ∨ HasPrimeOneDeletion Q

theorem weighted_card_shape_rigid (C D : WeightedCopy A Q w) (hA : Oriented A)
    (hQ : Tournament Q) (hw : ∀ i, 0 < w i) (diff : Function.Injective w)
    (shape : RigidCardShape Q) (same : C.carrier = D.carrier) : ∀ i, C.part i = D.part i := by
  classical
  rcases shape with two|⟨hc,pr⟩|⟨a,hc,pr⟩
  · let e : I ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using two)
    let a := e.symm 0
    let b := e.symm 1
    have ab : a ≠ b := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective h)
    have other (i : I) (hn : i ≠ a) : i = b := by
      apply e.injective
      have en : e i ≠ 0 := fun h => hn (e.injective (h.trans (e.apply_symm_apply 0).symm))
      have ee : e i = 1 := Fin.ext (by
        have lim := (e i).isLt
        have nonz : (e i).val ≠ 0 := fun h => en (Fin.ext h)
        omega)
      exact ee.trans (e.apply_symm_apply 1).symm
    have un : (∀ i, i ≠ a → Q a i) ∨ ∀ i, i ≠ a → Q i a := by
      rcases hQ.2 a b ab with arc|arc
      · exact Or.inl (fun i hi => (other i hi).symm ▸ arc)
      · exact Or.inr (fun i hi => (other i hi).symm ▸ arc)
    have fix := weighted_source_sink_fixed C D hA same a un
    intro i
    by_cases ia : i = a
    · exact ia.symm ▸ fix.1
    have rest (E : WeightedCopy A Q w) : E.carrier \ E.part a = E.part i := by
      rw [weighted_rest_carrier]
      ext x
      simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
      exact ⟨fun ⟨j,hj⟩ => ((other j.val j.2).trans (other i ia).symm) ▸ hj,
        fun h => ⟨⟨i,ia⟩,h⟩⟩
    exact (rest C).symm.trans (fix.2.trans (rest D))
  · let a : I := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I))
    exact weighted_prime_full_rigid C D hQ pr hc hw a (fun i j _ _ h => diff h) same
  · rcases one_extension_shape hQ a pr with prime|un|⟨b,ne,twin⟩
    · have hq : 3 ≤ Fintype.card I :=
        hc.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
      exact weighted_prime_full_rigid C D hQ prime hq hw a (fun i j _ _ h => diff h) same
    · have fix := weighted_source_sink_fixed C D hA same a un
      let P := weighted_drop C a
      let R := weighted_drop D a
      have toc : Tournament (fun i j : {i : I // i ≠ a} => Q i.val j.val) :=
        ⟨⟨fun i => hQ.1.1 i.val,fun i j => hQ.1.2 i.val j.val⟩,
          fun i j ne => hQ.2 i.val j.val (fun he => ne (Subtype.ext he))⟩
      let sp : {i : I // i ≠ a} := Classical.choice (Fintype.card_pos_iff.mp (by omega))
      have all := weighted_prime_full_rigid P R toc pr hc (fun i => hw i.val) sp
        (fun i j _ _ he => Subtype.ext (diff he))
        ((weighted_drop_carrier C a).trans (fix.2.trans (weighted_drop_carrier D a).symm))
      intro i
      by_cases ia : i = a
      · exact ia.symm ▸ fix.1
      · exact all ⟨i,ia⟩
    · exact weighted_twin_full_rigid C D hA hQ hw diff same a b ne twin pr hc

end OrientedBlowup

namespace OrientedBlowup.WeightedCopy

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}

theorem aligned_at_of_whole_loss_of_shape (C D : WeightedCopy A Q w)
    (hA : Oriented A) (hQ : Tournament Q)
    (distinct : Function.Injective w) (hw : ∀ k, 0 < w k)
    {i j : I} (shape : RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    (lost : C.carrier \ D.carrier ⊆ C.part i)
    (gained : D.carrier \ C.carrier ⊆ D.part j)
    (hi : ¬ C.Survives (C.carrier ∩ D.carrier) i)
    (hj : ¬ D.Survives (C.carrier ∩ D.carrier) j) : Nonempty (AlignedAt C D i) := by
  classical
  have eqC := C.weighted_difference_eq_missing D lost hi
  have eqD := D.weighted_difference_eq_missing C gained
    (by simpa only [Finset.inter_comm] using hj)
  have hw_eq := C.difference_card_eq D
  rw [eqC,eqD,C.size,D.size] at hw_eq
  have e := distinct hw_eq
  subst j
  let P := weighted_drop C i
  let R := weighted_drop D i
  have cov : P.carrier = R.carrier := by
    rw [show P.carrier = C.carrier \ C.part i from weighted_drop_carrier C i,
      show R.carrier = D.carrier \ D.part i from weighted_drop_carrier D i,← eqC,← eqD]
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  let hQ' : Tournament (fun u v : {k : I // k ≠ i} => Q u.1 v.1) :=
    ⟨⟨fun x => hQ.1.1 x.1,fun x y => hQ.1.2 x.1 y.1⟩,
      fun x y ne => hQ.2 x.1 y.1 (fun e => ne (Subtype.ext e))⟩
  have hh := weighted_card_shape_rigid P R hA hQ' (fun k => hw k.1)
    (fun x y eq => Subtype.ext (distinct eq)) shape cov
  exact ⟨⟨lost,gained,fun k kn => hh ⟨k,kn⟩⟩⟩

end OrientedBlowup.WeightedCopy

namespace OrientedBlowup.WeightedCopy

variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}
theorem aligned_at_of_rigid_card (C D : WeightedCopy A Q w)
    (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ k, 0 < w k) (distinct : Function.Injective w)
    (hC : C.OutsideIndependent) (hD : D.OutsideIndependent)
    {i : I} (shape : RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    {b : V} (hb : b ∈ C.part i) (hbD : b ∉ D.carrier) :
    Nonempty (AlignedAt C D i) := by
  classical
  let : Nonempty I := ⟨i⟩
  have hc : b ∈ C.carrier \ D.carrier := Finset.mem_sdiff.mpr ⟨C.part_subset i hb,hbD⟩
  have ht := Finset.card_pos.mpr (show (C.carrier \ D.carrier).Nonempty from ⟨b,hc⟩)
  obtain ⟨k,j,hl,hg,_⟩ := C.differences_one_part D hC hD hQ.2
  have he := C.unique_part hb (hl hc)
  subst k
  have hm := prime_mixed hp (by omega : 3 ≤ Fintype.card I)
  have allC (hn : C.Survives (C.carrier ∩ D.carrier) i) :
      ∀ k, C.Survives (C.carrier ∩ D.carrier) k := fun k =>
    if h : k=i then h.symm ▸ hn else C.survives_of_diff_one_part D hw hl h
  have allD (hn : D.Survives (C.carrier ∩ D.carrier) j) :
      ∀ k, D.Survives (C.carrier ∩ D.carrier) k := by
    intro k
    by_cases h : k=j
    · exact h.symm ▸ hn
    · simpa only [Finset.inter_comm] using D.survives_of_diff_one_part C hw hg h
  by_cases hn : C.Survives (C.carrier ∩ D.carrier) i
  · exact C.aligned_at_of_full_overlap D hQ hp hm distinct (allC hn)
      (C.survives_all_other_of_prime D hp hm (by omega) hw hg (allC hn)) hl hg ht
  · have hnot : ¬ D.Survives (C.carrier ∩ D.carrier) j := by
      intro contra
      have h := D.survives_all_other_of_prime C hp hm (by omega) hw hl
        (by simpa only [Finset.inter_comm] using allD contra)
      exact hn (by simpa only [Finset.inter_comm] using h i)
    exact C.aligned_at_of_whole_loss_of_shape D hA hQ distinct hw shape hl hg hn hnot
end OrientedBlowup.WeightedCopy

namespace OrientedBlowup
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {w : I → ℕ}
theorem weighted_distinct_two_rigid_no_two_isolates
    (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    {i j : I} (ij : i ≠ j) (goodi : RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    (goodj : RigidCardShape (fun u v : {k : I // k ≠ j} => Q u.1 v.1))
    (sat : WeightedBaseLiteralSat A Q w) {a b : V} (ab : a ≠ b)
    (ha : Isolated A a) (_hb : Isolated A b) : False := by
  classical
  have h3 : 3 ≤ Fintype.card I := by omega
  obtain ⟨C,_,_⟩ := weighted_base_insert_old_copy hQ.2 h3 hw sat ab ha
  have out (D : WeightedCopy A Q w) : D.OutsideIndependent := by
    intro x hx y hy h
    exact h.elim (fun h' => sat.1 ⟨D,x,y,h',hx,hy⟩) (fun h' => sat.1 ⟨D,y,x,h',hy,hx⟩)
  have avoid (x : V) (hx : x ∈ C.carrier) : ∃ D : WeightedCopy A Q w, x ∉ D.carrier := by
    obtain ⟨y,_,_,hy,_⟩ := C.two_neighbors_weighted_base hQ.2 h3 hw hx
    have ax : a ≠ x := fun e => ha y (e.symm ▸ hy)
    obtain ⟨D,_,hn⟩ := weighted_base_insert_old_copy hQ.2 h3 hw sat ax ha
    exact ⟨D,hn⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw i : 0 < (C.part i).card)
  obtain ⟨D,hxD⟩ := avoid x (C.part_subset i hx)
  obtain ⟨P⟩ := C.aligned_at_of_rigid_card D hA hQ hp hq hw distinct (out C) (out D) goodi hx hxD
  have hnonempty : (D.carrier \ C.carrier).Nonempty := by
    apply Finset.card_pos.mp
    rw [← C.difference_card_eq D]
    exact Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨C.part_subset i hx,hxD⟩⟩
  obtain ⟨v,hv⟩ := hnonempty
  obtain ⟨hvD,hvC⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw j : 0 < (C.part j).card)
  obtain ⟨vb,bv⟩ := P.directions ij.symm hvD hvC hy
  have hAdj : Adj A v y := by
    rcases hQ.2 i j ij with h | h
    · exact Or.inl (vb.mpr h)
    · exact Or.inr (bv.mpr h)
  obtain ⟨E,hyE⟩ := avoid y (C.part_subset j hy)
  have hvE : v ∈ E.carrier := by
    by_contra hn
    exact out E v hn y hyE hAdj
  obtain ⟨R⟩ := C.aligned_at_of_rigid_card E hA hQ hp hq hw distinct (out C) (out E) goodj hy hyE
  obtain ⟨k,ki,kj,kn⟩ := prime_separates_two_indices hQ hp h3 ij
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by rw [C.size]; exact hw k : 0 < (C.part k).card)
  exact kn ((P.directions ki hvD hvC hz).1.symm.trans (R.directions kj hvE hvC hz).1)

theorem weighted_distinct_two_rigid_linear_lower [Fintype V]
    (hA : Oriented A) (hQ : Tournament Q) (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I)
    (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    {i j : I} (ij : i ≠ j) (goodi : RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1))
    (goodj : RigidCardShape (fun u v : {k : I // k ≠ j} => Q u.1 v.1))
    (sat : WeightedBaseLiteralSat A Q w) : Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,ab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact weighted_distinct_two_rigid_no_two_isolates hA hQ hp hq hw distinct ij goodi goodj sat ab ha hb

end OrientedBlowup

namespace OrientedBlowup

variable {V I L : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
variable {Q : I → I → Prop} {w : I → ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem prime_equiv_pullback {R : L → L → Prop} (hp : IsPrime R) (e : I ≃ L) :
    IsPrime (fun i j => R (e i) (e j)) := by
  intro M hm
  let S := e.symm ⁻¹' M
  have sm : IsModule R S := by
    intro k hk a ha b hb
    have sim := hm (e.symm k) hk (e.symm a) ha (e.symm b) hb
    simpa using sim
  rcases hp S sm with h|h
  · left
    intro x hx y hy
    apply e.injective
    apply h
    · change e.symm (e x) ∈ M
      simpa using hx
    · change e.symm (e y) ∈ M
      simpa using hy
  · right
    apply Set.eq_univ_of_forall
    intro x
    have h' : e x ∈ S := by rw [h]; exact Set.mem_univ _
    change e.symm (e x) ∈ M at h'
    simpa using h'

private def two_subtype_equiv {i j : I} (ne : i ≠ j) :
    {a : {k : I // k ≠ i} // a ≠ ⟨j,ne.symm⟩} ≃ {k : I // k ≠ i ∧ k ≠ j} where
  toFun x := ⟨x.val.val,x.val.property,fun ex => x.property (Subtype.ext ex)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,fun ex => x.property.2 (congrArg Subtype.val ex)⟩
  left_inv _x := Subtype.ext (Subtype.ext rfl)
  right_inv _x := Subtype.ext rfl

theorem rigid_card_of_two_deleted_prime {i j : I} (ne : i ≠ j) (hq : 5 ≤ Fintype.card I)
    (hp : IsPrime (fun u v : {k : I // k ≠ i ∧ k ≠ j} => Q u.1 v.1)) :
    RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1) := by
  refine Or.inr (Or.inr ⟨⟨j,ne.symm⟩,?_,?_⟩)
  · rw [WeightedCopy.deleted_card_size,WeightedCopy.deleted_card_size]
    omega
  · exact prime_equiv_pullback hp (two_subtype_equiv ne)

/-- The classical tournament inputs are only the cardinality-three case,
two prime single-deletion cards, or one prime double-deletion card. -/
def DistinctWeightsPrimeCertificate (Q : I → I → Prop) : Prop :=
  Fintype.card I = 3 ∨
    (4 ≤ Fintype.card I ∧
      ∃ i j : I, i ≠ j ∧ PrimeDeletedCard Q i ∧ PrimeDeletedCard Q j) ∨
    (5 ≤ Fintype.card I ∧
      ∃ i j : I, i ≠ j ∧
        IsPrime (fun u v : {k : I // k ≠ i ∧ k ≠ j} => Q u.1 v.1))

theorem distinct_prime_certificate_rigid (cert : DistinctWeightsPrimeCertificate Q) :
    ∃ i j : I, i ≠ j ∧
      RigidCardShape (fun u v : {k : I // k ≠ i} => Q u.1 v.1) ∧
      RigidCardShape (fun u v : {k : I // k ≠ j} => Q u.1 v.1) := by
  classical
  rcases cert with three|⟨hq,i,j,ne,pi,pj⟩|⟨hq,i,j,ne,p⟩
  · let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,ne⟩ := exists_pair_ne I
    refine ⟨i,j,ne,Or.inl ?_,Or.inl ?_⟩ <;> rw [WeightedCopy.deleted_card_size,three]
  · have card (a : I) : 3 ≤ Fintype.card {k : I // k ≠ a} := by
      rw [WeightedCopy.deleted_card_size]
      omega
    exact ⟨i,j,ne,Or.inr (Or.inl ⟨card i,pi⟩),Or.inr (Or.inl ⟨card j,pj⟩)⟩
  · let e : {k : I // k ≠ j ∧ k ≠ i} ≃ {k : I // k ≠ i ∧ k ≠ j} :=
      ⟨fun x => ⟨x.val,x.property.2,x.property.1⟩,
       fun x => ⟨x.val,x.property.2,x.property.1⟩,fun x => Subtype.ext rfl,
       fun x => Subtype.ext rfl⟩
    exact ⟨i,j,ne,rigid_card_of_two_deleted_prime ne hq p,
      rigid_card_of_two_deleted_prime ne.symm hq (prime_equiv_pullback p e)⟩

/-- Literal linear bounds for every prime tournament covered by the structural
certificate. Positivity (not weights at least two) is sufficient. -/
theorem weighted_distinct_prime_linear [Fintype V] (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hw : ∀ i, 0 < w i) (distinct : Function.Injective w)
    (cert : DistinctWeightsPrimeCertificate Q) (hn : (∑ i, w i) ≤ Fintype.card V) :
    (∃ B : V → V → Prop, Oriented B ∧ WeightedBaseLiteralSat B Q w ∧
      (arcs B).card ≤ (∑ i, w i)*Fintype.card V) ∧
    ∀ B : V → V → Prop, Oriented B → WeightedBaseLiteralSat B Q w →
       Fintype.card V ≤ 2*(arcs B).card+1 := by
  obtain ⟨i,j,ne,hi,hj⟩ := distinct_prime_certificate_rigid cert
  exact ⟨weighted_base_linear_upper_at_order hQ hq hw hn,
    fun _ oriented sat => weighted_distinct_two_rigid_linear_lower oriented hQ hp hq hw distinct
      ne hi hj sat⟩

end OrientedBlowup

#print axioms OrientedBlowup.one_extension_shape
#print axioms OrientedBlowup.weighted_card_shape_rigid
#print axioms OrientedBlowup.distinct_prime_certificate_rigid
#print axioms OrientedBlowup.weighted_distinct_prime_linear
