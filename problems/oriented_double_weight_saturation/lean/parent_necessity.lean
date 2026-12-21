module

public import problems.oriented_double_weight_saturation.lean.literal
public import problems.oriented_double_weight_saturation.lean.parent_card

/-! Prime-parent necessity and rigidity of orientations between active parts. -/

@[expose] public section

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

structure OneDoubleBlockCard (A : V → V → Prop) (Q : I → I → Prop) (h : I) (u : ℕ)
    (E : (missingGraph A).ConnectedComponent) where
  copy : WeightedCopy A Q (oneDoubleWeight h u)
  label : {B : (missingGraph A).ConnectedComponent // B ≠ E} → I
  keeps : ∀ B, weightedMissingBlock B.1 ⊆ copy.part (label B)
  onto : Function.Surjective label

theorem oneDouble_block_card (h : I) (hQ : Complete Q) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)
    (E : (missingGraph A).ConnectedComponent) :
    Nonempty (OneDoubleBlockCard A Q h u E) := by
  classical
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty E
  obtain ⟨D,hxD⟩ := rules.avoid x
  have ex := (weightedMissingBlock_mem E x).mp hx
  have omitted : D.carrierᶜ = weightedMissingBlock E := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact (weightedMissingBlock_mem E y).mpr
        ((general_weighted_omit_same_component rules D (Finset.mem_compl.mp hy) hxD).trans ex)
    · rw [all E,Finset.card_compl,D.carrier_size,hsize]
      omega
  let J := {B : (missingGraph A).ConnectedComponent // B ≠ E}
  have sub (B : J) : weightedMissingBlock B.1 ⊆ D.carrier :=
    general_weighted_unaffected_block rules D hxD B.1 (ex.symm ▸ B.2)
  have p (B : J) : ∃ i, weightedMissingBlock B.1 ⊆ D.part i :=
    general_weighted_block_in_part D hQ B.1 (sub B)
  let f (B : J) : I := Classical.choose (p B)
  have hf (B : J) : weightedMissingBlock B.1 ⊆ D.part (f B) := Classical.choose_spec (p B)
  have onto : Function.Surjective f := by
    intro i
    have ct : 0 < (D.part i).card := by
      rw [D.size,oneDoubleWeight]
      split <;> omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp ct
    let B := (missingGraph A).connectedComponentMk z
    have n : B ≠ E := by
      intro e
      have zz := (weightedMissingBlock_mem E z).mpr e
      rw [← omitted] at zz
      exact (Finset.mem_compl.mp zz) (D.part_subset i hz)
    have zB : z ∈ weightedMissingBlock B := (weightedMissingBlock_mem B z).mpr rfl
    exact ⟨⟨B,n⟩,D.unique_part (hf ⟨B,n⟩ zB) hz⟩
  exact ⟨⟨D,f,hf,onto⟩⟩

namespace OneDoubleBlockCard

variable {h : I} {E : (missingGraph A).ConnectedComponent}
variable (C : OneDoubleBlockCard A Q h u E)
variable (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)

omit [Fintype I] in
include all in
theorem collision_heavy (hu : 0 < u) {B D : {B : (missingGraph A).ConnectedComponent // B ≠ E}}
    (ne : B ≠ D) (eq : C.label B = C.label D) : C.label B = h := by
  classical
  by_contra hn
  have dis := weightedMissingBlock_disjoint (fun e => ne (Subtype.ext e))
  have sub : weightedMissingBlock B.1 ∪ weightedMissingBlock D.1 ⊆ C.copy.part (C.label B) :=
    Finset.union_subset (C.keeps B) ((congrArg C.copy.part eq.symm) ▸ C.keeps D)
  have lc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,all,all,C.copy.size,oneDoubleWeight,ite_eq_right hn] at lc
  omega

omit [Fintype I] in
include all in
theorem no_three (hu : 0 < u) {B D F : {B : (missingGraph A).ConnectedComponent // B ≠ E}}
    (neBD : B ≠ D) (neBF : B ≠ F) (neDF : D ≠ F)
    (eB : C.label B = C.label F) (eD : C.label D = C.label F) : False := by
  classical
  have dBD := weightedMissingBlock_disjoint (A := A) (fun e => neBD (Subtype.ext e))
  let S := weightedMissingBlock B.1 ∪ weightedMissingBlock D.1
  obtain ⟨x,hx⟩ := weightedMissingBlock_nonempty F.1
  have hn : x ∉ S := by
    intro hxS
    rcases Finset.mem_union.mp hxS with h|h
    · exact neBF (Subtype.ext (((weightedMissingBlock_mem B.1 x).mp h).symm.trans
        ((weightedMissingBlock_mem F.1 x).mp hx)))
    · exact neDF (Subtype.ext (((weightedMissingBlock_mem D.1 x).mp h).symm.trans
        ((weightedMissingBlock_mem F.1 x).mp hx)))
  have sub : insert x S ⊆ C.copy.part (C.label F) := Finset.insert_subset_iff.mpr
    ⟨C.keeps F hx,Finset.union_subset ((congrArg C.copy.part eB) ▸ C.keeps B)
      ((congrArg C.copy.part eD) ▸ C.keeps D)⟩
  have lc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn,show S.card = u+u by
    rw [Finset.card_union_of_disjoint dBD,all,all],C.copy.size,oneDoubleWeight] at lc
  split at lc <;> omega

omit [Fintype I] in
include all in
theorem collision_pair_unique (hu : 0 < u)
    {B D F G : {B : (missingGraph A).ConnectedComponent // B ≠ E}}
    (neBD : B ≠ D) (eqBD : C.label B = C.label D)
    (neFG : F ≠ G) (eqFG : C.label F = C.label G) :
    (F = B ∧ G = D) ∨ (F = D ∧ G = B) := by
  classical
  have hd := C.collision_heavy all hu neBD eqBD
  have hf := C.collision_heavy all hu neFG eqFG
  have member (L : {B : (missingGraph A).ConnectedComponent // B ≠ E})
      (hl : C.label L = h) : L = B ∨ L = D := by
    by_contra H
    push Not at H
    exact C.no_three all hu neBD H.1.symm H.2.symm (hd.trans hl.symm)
      (eqBD.symm.trans (hd.trans hl.symm))
  rcases member F hf with rfl|rfl <;> rcases member G (eqFG.symm.trans hf) with rfl|rfl
  · exact (neFG rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (neFG rfl).elim

omit [DecidableEq V] in
theorem collision_exists (card : Fintype.card (missingGraph A).ConnectedComponent =
      Fintype.card I+2) :
    ∃ B D : {B : (missingGraph A).ConnectedComponent // B ≠ E},
      C.label B = C.label D ∧ B ≠ D := by
  classical
  have no : ¬ Function.Injective C.label := by
    intro hi
    have h := Fintype.card_le_of_injective C.label hi
    rw [Fintype.card_subtype_compl (fun B => B = E),Fintype.card_subtype_eq,card] at h
    omega
  unfold Function.Injective at no
  push Not at no
  exact no

omit [DecidableEq V] [Fintype I] in
theorem cross (B D : {B : (missingGraph A).ConnectedComponent // B ≠ E})
    (ne : C.label B ≠ C.label D) {x y : V}
    (hx : x ∈ weightedMissingBlock B.1) (hy : y ∈ weightedMissingBlock D.1) :
    A x y ↔ Q (C.label B) (C.label D) :=
  C.copy.cross _ _ ne _ (C.keeps B hx) _ (C.keeps D hy)

end OneDoubleBlockCard
end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

omit [DecidableEq I] in
theorem oneDouble_number_of_blocks (hu : 0 < u)
    (hV : Fintype.card V = (Fintype.card I+2)*u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u) :
    Fintype.card (missingGraph A).ConnectedComponent = Fintype.card I+2 := by
  classical
  have sum := weightedMissingBlock_sum (A := A)
  simp_rw [all] at sum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  exact Nat.mul_right_cancel hu (sum.trans hV)

theorem oneDouble_no_persistent_pair (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)
    {B D : (missingGraph A).ConnectedComponent} (ne : B ≠ D)
    (forced : ∀ {E : (missingGraph A).ConnectedComponent} (C : OneDoubleBlockCard A Q h u E)
      (nB : B ≠ E) (nD : D ≠ E), C.label ⟨B,nB⟩ = C.label ⟨D,nD⟩) : False := by
  classical
  let J := (missingGraph A).ConnectedComponent
  have hV : Fintype.card V = (Fintype.card I+2)*u := by rw [hsize,oneDoubleWeight_sum]; ring
  have card : Fintype.card J = Fintype.card I+2 := oneDouble_number_of_blocks hu hV all
  obtain ⟨CB⟩ := oneDouble_block_card h hQ hu rules hsize all B
  obtain ⟨R,T,eqRT,neRT⟩ := CB.collision_exists card
  let omitSet : Finset J := {B,D,R.1,T.1}
  have cap : omitSet.card ≤ 4 := by
    change (insert B (insert D ({R.1,T.1} : Finset J))).card ≤ 4
    have c := Finset.card_insert_le B (insert D ({R.1,T.1} : Finset J))
    have c' := Finset.card_insert_le D ({R.1,T.1} : Finset J)
    have c'' := Finset.card_le_two (a := R.1) (b := T.1)
    omega
  have outside : ∃ S : J, S ∉ omitSet := by
    by_contra hn
    push Not at hn
    have e : omitSet = Finset.univ := Finset.eq_univ_of_forall hn
    rw [e,Finset.card_univ,card] at cap
    omega
  obtain ⟨S,hs⟩ := outside
  have nB : B ≠ S := fun e => hs (by simp [omitSet,← e])
  have nD : D ≠ S := fun e => hs (by simp [omitSet,← e])
  have nR : R.1 ≠ S := fun e => hs (by simp [omitSet,← e])
  have nT : T.1 ≠ S := fun e => hs (by simp [omitSet,← e])
  obtain ⟨CS⟩ := oneDouble_block_card h hQ hu rules hsize all S
  let B' : {U : J // U ≠ S} := ⟨B,nB⟩
  let D' : {U : J // U ≠ S} := ⟨D,nD⟩
  let R' : {U : J // U ≠ S} := ⟨R.1,nR⟩
  let T' : {U : J // U ≠ S} := ⟨T.1,nT⟩
  have nBD' : B' ≠ D' := fun e => ne (congrArg Subtype.val e)
  have fBD : CS.label B' = CS.label D' := forced CS nB nD
  have rT : CS.label R' ≠ CS.label T' := by
    intro h
    have ne' : R' ≠ T' := fun e => neRT (Subtype.ext (congrArg (fun v : {U : J // U ≠ S} => v.1) e))
    rcases CS.collision_pair_unique all hu nBD' fBD ne' h with ⟨er,_⟩|⟨_,et⟩
    · exact R.2 (congrArg Subtype.val er)
    · exact T.2 (congrArg Subtype.val et)
  obtain ⟨k,kR,kT,kbad⟩ := general_weighted_prime_separates_pair hp hq rT
  obtain ⟨W',hw'⟩ := CS.onto k
  have repr : ∃ X : {U : J // U ≠ S}, X.1 ≠ B ∧ CS.label X = k := by
    by_cases wB : W'.1=B
    · have eq : W' = B' := Subtype.ext wB
      exact ⟨D',ne.symm,fBD.symm.trans (eq ▸ hw')⟩
    · exact ⟨W',wB,hw'⟩
  obtain ⟨X,xB,hx⟩ := repr
  let X' : {U : J // U ≠ B} := ⟨X.1,xB⟩
  have hxR : CS.label X ≠ CS.label R' := fun e => kR (hx.symm.trans e)
  have hxT : CS.label X ≠ CS.label T' := fun e => kT (hx.symm.trans e)
  have xR : X' ≠ R := fun e => hxR (congrArg CS.label (Subtype.ext (congrArg (fun v : {U : J // U ≠ B} => v.1) e)))
  have xT : X' ≠ T := fun e => hxT (congrArg CS.label (Subtype.ext (congrArg (fun v : {U : J // U ≠ B} => v.1) e)))
  have nxr : CB.label X' ≠ CB.label R := by
    intro e
    exact CB.no_three all hu neRT xR.symm xT.symm e.symm (eqRT.symm.trans e.symm)
  have nxt : CB.label X' ≠ CB.label T := fun h => nxr (h.trans eqRT.symm)
  have s₁ := CS.cross X R' hxR (weightedBlockRep_mem X.1) (weightedBlockRep_mem R.1)
  have s₂ := CS.cross X T' hxT (weightedBlockRep_mem X.1) (weightedBlockRep_mem T.1)
  have b₁ := CB.cross X' R nxr (weightedBlockRep_mem X.1) (weightedBlockRep_mem R.1)
  have b₂ := CB.cross X' T nxt (weightedBlockRep_mem X.1) (weightedBlockRep_mem T.1)
  rw [hx] at s₁ s₂
  rw [eqRT] at b₁
  exact kbad (s₁.symm.trans (b₁.trans (b₂.symm.trans s₂)))

theorem oneDouble_uniform_cross (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)
    {B D : (missingGraph A).ConnectedComponent} (ne : B ≠ D) :
    ∀ x ∈ weightedMissingBlock B, ∀ y ∈ weightedMissingBlock D,
      A x y ↔ A (weightedBlockRep B) (weightedBlockRep D) := by
  classical
  by_contra nonuniform
  apply oneDouble_no_persistent_pair h hQ hp hq hu rules hsize all ne
  intro E C nB nD
  by_contra hh
  exact nonuniform (fun x hx y hy => (C.cross ⟨B,nB⟩ ⟨D,nD⟩ hh hx hy).trans
    (C.cross ⟨B,nB⟩ ⟨D,nD⟩ hh (weightedBlockRep_mem B) (weightedBlockRep_mem D)).symm)

end OrientedBlowup

namespace OrientedBlowup

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

open scoped Classical

noncomputable def oneDoubleQuotient (A : V → V → Prop)
    (B D : (missingGraph A).ConnectedComponent) : Prop :=
  A (weightedBlockRep B) (weightedBlockRep D)

omit [DecidableEq V] in
theorem oneDoubleQuotient_tournament (hA : Oriented A) : Tournament (oneDoubleQuotient A) := by
  refine ⟨⟨fun x => hA.1 _,fun x y => hA.2 _ _⟩,?_⟩
  intro B D hn
  have b := (weightedMissingBlock_mem B _).mp (weightedBlockRep_mem B)
  have d := (weightedMissingBlock_mem D _).mp (weightedBlockRep_mem D)
  change Adj A (weightedBlockRep B) (weightedBlockRep D)
  exact weighted_distinct_blocks_adj (fun e => hn (b.symm.trans (e.trans d)))

omit [DecidableEq V] [Fintype I] in
noncomputable def OneDoubleBlockCard.quotientPartition {h : I}
    {E : (missingGraph A).ConnectedComponent}
    (C : OneDoubleBlockCard A Q h u E) :
    Partition (fun x y : {B : (missingGraph A).ConnectedComponent // B ≠ E} =>
      oneDoubleQuotient A x.1 y.1) Q where
  label := C.label
  onto := C.onto
  cross B D ne := C.cross B D ne (weightedBlockRep_mem B.1) (weightedBlockRep_mem D.1)

omit [DecidableEq V] in
private theorem component_outside_four
    (hc : 5 ≤ Fintype.card (missingGraph A).ConnectedComponent)
    (a b c d : (missingGraph A).ConnectedComponent) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := by
  classical
  by_contra hn
  let S : Finset (missingGraph A).ConnectedComponent := {a,b,c,d}
  have eq : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_contra hm
    simp [S] at hm
    exact hn ⟨x,hm⟩
  have cap : S.card ≤ 4 := by
    change (insert a (insert b ({c,d} : Finset (missingGraph A).ConnectedComponent))).card ≤ 4
    have hc₁ := Finset.card_insert_le a (insert b ({c,d} : Finset (missingGraph A).ConnectedComponent))
    have hc₂ := Finset.card_insert_le b ({c,d} : Finset (missingGraph A).ConnectedComponent)
    have hc₃ := Finset.card_le_two (a := c) (b := d)
    omega
  rw [eq,Finset.card_univ] at cap
  omega

theorem oneDoubleQuotient_prime (h : I) (hQ : Complete Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u) :
    IsPrime (oneDoubleQuotient A) := by
  classical
  let J := (missingGraph A).ConnectedComponent
  have hv : Fintype.card V = (Fintype.card I+2)*u := by rw [hsize,oneDoubleWeight_sum]; ring
  have card : 5 ≤ Fintype.card J := by
    rw [oneDouble_number_of_blocks hu hv all]
    omega
  intro M hm
  by_contra hn
  push Not at hn
  obtain ⟨a,ha,b,hb,ab⟩ := hn.1
  have outside : ∃ c, c ∉ M := by
    by_contra ho
    push Not at ho
    exact hn.2 (Set.eq_univ_of_forall ho)
  obtain ⟨z,hz⟩ := outside
  have same {E : J} (C : OneDoubleBlockCard A Q h u E) {x y : {B : J // B ≠ E}}
      (hx : x.1 ∈ M) (hy : y.1 ∈ M) (have_out : ∃ z : {B : J // B ≠ E}, z.1 ∉ M) :
      C.label x = C.label y := by
    let T : Set {B : J // B ≠ E} := {B | B.1 ∈ M}
    have mod : IsModule (fun x y : {B : J // B ≠ E} => oneDoubleQuotient A x.1 y.1) T :=
      fun x hx y hy z hz => hm x.1 hx y.1 hy z.1 hz
    have small := module_one_fibre C.quotientPartition hp (prime_mixed hp hq) mod have_out
    exact small ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  have noThird (c : J) (hc : c ∈ M) : c=a ∨ c=b := by
    by_contra bad
    push Not at bad
    obtain ⟨E,Ea,Eb,Ec,Ez⟩ := component_outside_four card a b c z
    obtain ⟨C⟩ := oneDouble_block_card h hQ hu rules hsize all E
    let a' : {B : J // B ≠ E} := ⟨a,Ea.symm⟩
    let b' : {B : J // B ≠ E} := ⟨b,Eb.symm⟩
    let c' : {B : J // B ≠ E} := ⟨c,Ec.symm⟩
    let z' : {B : J // B ≠ E} := ⟨z,Ez.symm⟩
    exact C.no_three all hu (fun e => ab (congrArg Subtype.val e))
      (fun e => bad.1 (congrArg Subtype.val e).symm)
      (fun e => bad.2 (congrArg Subtype.val e).symm)
      (same C (x := a') (y := c') ha hc ⟨z',hz⟩)
      (same C (x := b') (y := c') hb hc ⟨z',hz⟩)
  apply oneDouble_no_persistent_pair h hQ hp hq hu rules hsize all ab
  intro E C ea eb
  obtain ⟨k,ka,kb,kE,_⟩ := component_outside_four card a b E E
  have hk : k ∉ M := fun hk => (noThird k hk).elim ka kb
  exact same C ha hb ⟨⟨k,kE⟩,hk⟩

namespace OneDoubleBlockCard

variable {h : I} {E : (missingGraph A).ConnectedComponent} (C : OneDoubleBlockCard A Q h u E)
variable (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u)

include all in
theorem label_fiber_count (hu : 0 < u)
    (card : Fintype.card (missingGraph A).ConnectedComponent = Fintype.card I+2) (i : I) :
    ((Finset.univ : Finset {B : (missingGraph A).ConnectedComponent // B ≠ E}).filter
      (fun B => C.label B = i)).card = if i=h then 2 else 1 := by
  classical
  by_cases e : i=h
  · subst i
    obtain ⟨B,D,eq,ne⟩ := C.collision_exists card
    have Bc := C.collision_heavy all hu ne eq
    have Dc := eq.symm.trans Bc
    have H : (Finset.univ.filter (fun B => C.label B = h)) = ({B,D} : Finset _) := by
      ext F
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hc
        by_contra bad
        push Not at bad
        exact C.no_three all hu ne bad.1.symm bad.2.symm (Bc.trans hc.symm) (Dc.trans hc.symm)
      · rintro (rfl | rfl) <;> assumption
    rw [H,Finset.card_insert_of_notMem (by simpa using ne),Finset.card_singleton,ite_eq_left rfl]
  · obtain ⟨B,hB⟩ := C.onto i
    have H : (Finset.univ.filter (fun B => C.label B = i)) = ({B} : Finset _) := by
      ext F
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hf => by
        by_contra hn
        exact e (hB.symm.trans (C.collision_heavy all hu (fun e => hn e.symm) (hB.trans hf.symm))),
        fun h => h.symm ▸ hB⟩
    rw [H,Finset.card_singleton,ite_eq_right e]

end OneDoubleBlockCard

theorem oneDoubleQuotient_doubled_cards (h : I) (hQ : Complete Q) (hu : 0 < u)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (hsize : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u)
    (all : ∀ B : (missingGraph A).ConnectedComponent, (weightedMissingBlock B).card = u) :
    DoubledCard (oneDoubleQuotient A) Q h := by
  classical
  have hV : Fintype.card V = (Fintype.card I+2)*u := by rw [hsize,oneDoubleWeight_sum]; ring
  intro E
  obtain ⟨C⟩ := oneDouble_block_card h hQ hu rules hsize all E
  exact ⟨C.label,C.label_fiber_count all hu (oneDouble_number_of_blocks hu hV all),
    C.quotientPartition.cross⟩

end OrientedBlowup

namespace OrientedBlowup

variable {V U I : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype I] [DecidableEq I]
variable {A : V → V → Prop} {Q : I → I → Prop} {u : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem prime_relabel_of_prime (e : V ≃ U) (hp : IsPrime A) : IsPrime (relabel e A) := by
  intro M hm
  let L : Set V := e ⁻¹' M
  have hl : IsModule A L := by
    intro k hk a ha b hb
    simpa [relabel] using hm (e k) hk (e a) ha (e b) hb
  rcases hp L hl with h | h
  · left
    intro a ha b hb
    have ha' : e.symm a ∈ L := by simpa [L] using ha
    have hb' : e.symm b ∈ L := by simpa [L] using hb
    exact e.symm.injective (h ha' hb')
  · right
    apply Set.eq_univ_of_forall
    intro a
    have ha' : e.symm a ∈ L := by rw [h]; exact Set.mem_univ _
    simpa [L] using ha'

omit [Fintype I] in
theorem doubledCard_relabel (e : V ≃ U) {h : I} (hc : DoubledCard A Q h) :
    DoubledCard (relabel e A) Q h := by
  classical
  intro v
  obtain ⟨f,hm,ha⟩ := hc (e.symm v)
  let g : {j : U // j ≠ v} ≃ {j : V // j ≠ e.symm v} :=
    { toFun := fun j => ⟨e.symm j.1,fun h => j.2 (e.symm.injective h)⟩
      invFun := fun j => ⟨e j.1,fun h => j.2 (e.injective (h.trans (e.apply_symm_apply v).symm))⟩
      left_inv := fun j => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun j => Subtype.ext (e.symm_apply_apply _) }
  refine ⟨f ∘ g,fun i => ?_,fun x y h => ha (g x) (g y) h⟩
  have eq : ((Finset.univ.filter (fun z => (f ∘ g) z = i)).map g.toEmbedding) =
      (Finset.univ.filter (fun z => f z = i)) := by
    ext x
    simp
  rw [← hm i,← eq,Finset.card_map]

def HasOneDoubleParent (Q : I → I → Prop) (h : I) : Prop :=
  ∃ R : Fin (Fintype.card I+2) → Fin (Fintype.card I+2) → Prop,
    Tournament R ∧ IsPrime R ∧ DoubledCard R Q h

theorem oneDouble_parent_of_rules (h : I) (hQ : Tournament Q) (hp : IsPrime Q)
    (hq : 3 ≤ Fintype.card I) (hu : 0 < u) (hA : Oriented A)
    (rules : GeneralWeightedCoreRules A Q (oneDoubleWeight h u))
    (C : WeightedCopy A Q (oneDoubleWeight h u)) : HasOneDoubleParent Q h := by
  classical
  have hs : Fintype.card V = (∑ i, oneDoubleWeight h u i) + C.carrierᶜ.card := by
    have e := Finset.card_add_card_compl C.carrier
    rwa [C.carrier_size,eq_comm] at e
  obtain ⟨eq,all⟩ := oneDouble_equal_blocks_of_residue h hQ.2 hp hq hu hA rules hs
    (oneDouble_residue_at_least h hQ.2 hp hq hu rules C)
  have size : Fintype.card V = (∑ i, oneDoubleWeight h u i) + u := by simpa [eq] using hs
  have hV : Fintype.card V = (Fintype.card I+2)*u := by rw [size,oneDoubleWeight_sum]; ring
  have num := oneDouble_number_of_blocks hu hV all
  let e : (missingGraph A).ConnectedComponent ≃ Fin (Fintype.card I+2) :=
    Fintype.equivOfCardEq (num.trans (Fintype.card_fin _).symm)
  let R := oneDoubleQuotient A
  have ht := oneDoubleQuotient_tournament hA
  have hr : Tournament (relabel e R) := by
    refine ⟨relabel_oriented e ht.1,?_⟩
    intro x y ne
    exact ht.2 _ _ (fun h => ne (e.symm.injective h))
  exact ⟨relabel e R,hr,
    prime_relabel_of_prime e (oneDoubleQuotient_prime h hQ.2 hp hq hu rules size all),
    doubledCard_relabel e (oneDoubleQuotient_doubled_cards h hQ.2 hu rules size all)⟩

theorem oneDouble_parent_of_sat_two_isolates (h : I) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 2 ≤ u) (hA : Oriented A)
    (sat : GeneralWeightedLiteralSat A Q (oneDoubleWeight h u))
    {a b : V} (hab : a ≠ b) (ha : Isolated A a) (hb : Isolated A b) : HasOneDoubleParent Q h := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card I)
  have hw (i : I) : 2 ≤ oneDoubleWeight h u i := by
    unfold oneDoubleWeight
    split <;> omega
  obtain ⟨⟨C⟩,rules⟩ := general_weighted_sat_core_rules hQ.2 hw sat hab ha hb
  have oriented : Oriented (activeArc A) := ⟨fun x => hA.1 x.1,fun x y => hA.2 x.1 y.1⟩
  exact oneDouble_parent_of_rules h hQ hp hq (by omega) oriented rules C

theorem oneDouble_linear_lower_without_parent (h : I) (hQ : Tournament Q)
    (hp : IsPrime Q) (hq : 3 ≤ Fintype.card I) (hu : 2 ≤ u) (hA : Oriented A)
    (no : ¬ HasOneDoubleParent Q h)
    (sat : GeneralWeightedLiteralSat A Q (oneDoubleWeight h u)) :
    Fintype.card V ≤ 2*(arcs A).card+1 := by
  by_contra hn
  obtain ⟨a,b,hab,ha,hb⟩ := two_isolates_of_large (A := A) (by omega)
  exact no (oneDouble_parent_of_sat_two_isolates h hQ hp hq hu hA sat hab ha hb)

end OrientedBlowup
