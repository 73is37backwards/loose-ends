module

public import problems.eberhard_nonschurian_cameron.lean.BlockReconstruction
public import problems.eberhard_nonschurian_cameron.lean.JohnsonFusion

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Blocks
open Cameron.Signed
variable {α R : Type*} [Fintype α] [DecidableEq α] [Field R] [CharZero R]

/-- The full strong coordinate automorphism condition on the actual fission. -/
def SplitStrong (R : Type*) [Field R] [CharZero R] (p : Equiv.Perm (Fin 4 × α)) : Prop :=
  ∀ w : Wrd α, splitLabel R (w ∘ p) = splitLabel R w

omit [CharZero R] in
private theorem sign_as_bit (g : Equiv.Perm α) :
    ((g.sign : ℤ) : R) = if negBit g then -1 else 1 := by
  rcases Int.units_eq_one_or g.sign with hg|hg <;> simp [negBit,hg]

omit [Fintype α] [DecidableEq α] [CharZero R] in
private theorem bitProduct (s : SignWord) :
    (∏ i : Fin 4, if s i then (-1:R) else 1) = if parity s then -1 else 1 := by
  rw [Fin.prod_univ_four]
  unfold parity firstCheck secondCheck
  generalize s 0 = w
  generalize s 1 = x
  generalize s 2 = y
  generalize s 3 = z
  cases w <;> cases x <;> cases y <;> cases z <;> simp

omit [CharZero R] in
theorem fourAlt_word_parity (p : Fin 4 → Equiv.Perm α) :
    fourAlt (R := R) (wordOf p) = if parity (fun i => negBit (p i)) then -1 else 1 := by
  unfold fourAlt
  simp only [wordOf, alternating_perm, sign_as_bit]
  exact bitProduct _

/-- Every fission symmetry is an old orbit symmetry. -/
theorem splitStrong_oldStrong (p : Equiv.Perm (Fin 4 × α)) (hp : SplitStrong R p) : OldStrong p := by
  intro w
  have h : label w = label (w ∘ p) := (congrArg Prod.fst (hp w)).symm
  exact Quotient.exact h

/-- A fission symmetry has even block-rotation parity: the fission has removed
precisely the rotations that would exchange the two sign-halves. -/
theorem splitStrong_evenRotation (p : Equiv.Perm (Fin 4 × α)) (hp : SplitStrong R p)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ j : Fin 4, (j=0 ∨ j=2) ∧ ∀ k i, (p (k,i)).1=k-j := by
  obtain ⟨m,hm,he⟩ := oldStrong_mem_goodPlaces p (splitStrong_oldStrong p hp) a b c hab hac hbc
  have hword : identityWord α ∘ p = wordOf m.reord := by
    rw [he]
    rfl
  have hsign : fourAlt (R := R) (wordOf m.reord) = 1 := by
    rw [← hword]
    have heq := congrArg Prod.snd (hp (identityWord α))
    change fourAlt (R := R) (identityWord α ∘ p) = fourAlt (R := R) (identityWord α) at heq
    rw [heq]
    simp [identityWord, fourAlt_wordOf]
  rw [fourAlt_word_parity] at hsign
  have hp0 : parity m.signed.2 = false := by
    change parity (fun i => negBit (m.reord i)) = false
    by_contra hn
    have ht : parity (fun i => negBit (m.reord i)) = true := Bool.eq_true_of_not_eq_false hn
    simp [ht] at hsign
    norm_num at hsign
  have hodd := parity_rotation m.signed hm
  rw [hp0] at hodd
  have hfin : ∀ j : Fin 4, (j == 1 || j == 3) = false → j=0 ∨ j=2 := by decide
  refine ⟨m.shift,hfin _ hodd.symm,?_⟩
  intro k i
  rw [he]
  rfl

/-- The designated two blocks cannot be exchanged with the other two by a
strong automorphism of the fission. -/
theorem splitStrong_preservesEvenBlock (p : Equiv.Perm (Fin 4 × α)) (hp : SplitStrong R p)
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : Fin 4) (i : α) :
    ((p (k,i)).1 = 0 ∨ (p (k,i)).1 = 2) ↔ (k=0 ∨ k=2) := by
  obtain ⟨j,hj,hr⟩ := splitStrong_evenRotation p hp a b c hab hac hbc
  rw [hr]
  have hf : ∀ j k : Fin 4, (j=0 ∨ j=2) → (k-j=0 ∨ k-j=2 ↔ k=0 ∨ k=2) := by decide
  exact hf _ _ hj

/-- A third alphabet letter allows the sign of a permutation sending x to y
to be chosen independently of its action on x. -/
theorem perm_sign_send (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y : α) (s : Bool) : ∃ p : Equiv.Perm α, negBit p=s ∧ p x=y := by
  let p := Equiv.swap x y
  by_cases hp : negBit p=s
  · exact ⟨p,hp,Equiv.swap_apply_left _ _⟩
  · have haway : ∃ u v : α, u ≠ v ∧ u ≠ y ∧ v ≠ y := by
      by_cases hay : a=y
      · exact ⟨b,c,hbc,by rw [← hay]; exact hab.symm, by rw [← hay]; exact hac.symm⟩
      · by_cases hby : b=y
        · exact ⟨a,c,hac,hay,by rw [← hby]; exact hbc.symm⟩
        · exact ⟨a,b,hab,hay,hby⟩
    obtain ⟨u,v,huv,huy,hvy⟩ := haway
    let q := Equiv.swap u v
    have hq : negBit q = true := by simp [q,negBit,Equiv.Perm.sign_swap huv]
    refine ⟨p.trans q,?_,?_⟩
    · rw [negBit_trans,hq]
      have hb : ∀ i j : Bool, i≠j → (i ^^ true) = j := by decide
      exact hb _ _ hp
    · change q (p x)=y
      rw [show p x=y from Equiv.swap_apply_left _ _]
      exact Equiv.swap_apply_of_ne_of_ne huy.symm hvy.symm

/-- The histogram with a single marked position. -/
def oneMark (a b : α) (s : Fin 4 × α) : Wrd α := fun z => if z=s then b else a

/-- The old admissible group acts transitively on the unit-word histogram. -/
theorem oneMark_related (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s t : Fin 4 × α) : Related (oneMark a b s) (oneMark a b t) := by
  classical
  let j := t.1-s.1
  obtain ⟨v,hv⟩ := rotation_surjective j
  have hperm : ∀ k : Fin 4, ∃ q : Equiv.Perm α,
      negBit q = v k ∧ q (if k=t.1 then t.2 else a) = (if k=t.1 then s.2 else a) := by
    intro k
    exact perm_sign_send a b c hab hac hbc _ _ _
  choose q hq hmap using hperm
  let m : Move α := ⟨j,q⟩
  have hm : m.Valid := by
    have he : m.signed = (j,v) := by
      apply Prod.ext
      · rfl
      · funext k
        exact hq k
    change valid m.signed = true
    rw [he]
    exact hv
  have ht : m.place t = s := by
    apply Prod.ext
    · have hfin : ∀ a b : Fin 4, b-(b-a)=a := by decide
      exact hfin _ _
    · change q t.1 t.2=s.2
      simpa using hmap t.1
  refine ⟨m,hm,?_⟩
  funext z
  have hiff : m.place z=s ↔ z=t := by
    rw [← ht]
    exact m.place.apply_eq_iff_eq
  change (if z=t then b else a) = (if m.place z=s then b else a)
  simp [hiff]

omit [CharZero R] in
theorem oneMark_fourAlt_zero (a b : α) (hab : a ≠ b) (s : Fin 4 × α) :
    fourAlt (R := R) (oneMark a b s) = 0 := by
  by_contra hn
  have ht := (fourAlt_nonzero (R := R) (oneMark a b s)).mp hn
  have hfin : ∀ k : Fin 4, k+1≠k := by decide
  have hna : (s.1+1,a) ≠ s := fun h => hfin s.1 (congrArg Prod.fst h)
  have hnb : (s.1+1,b) ≠ s := fun h => hfin s.1 (congrArg Prod.fst h)
  have he : oneMark a b s (s.1+1,a)=oneMark a b s (s.1+1,b) := by simp [oneMark,hna,hnb]
  exact hab ((ht (s.1+1)).injective he)

/-- Fission does not split the transitive unit-word histogram. -/
theorem oneMark_split_equal (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s t : Fin 4 × α) : splitLabel R (oneMark a b s) = splitLabel R (oneMark a b t) := by
  apply Prod.ext
  · exact Quotient.sound (oneMark_related a b c hab hac hbc s t)
  · change fourAlt (R := R) (oneMark a b s) = fourAlt (R := R) (oneMark a b t)
    rw [oneMark_fourAlt_zero a b hab, oneMark_fourAlt_zero a b hab]

/-- Two unit words in different block parities are in the same fission cell,
but no strong coordinate automorphism of the fission can join them. -/
theorem sameCell_not_strongOrbit (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y : Wrd α, splitLabel R x = splitLabel R y ∧
      ∀ p : Equiv.Perm (Fin 4 × α), SplitStrong R p → y ≠ x ∘ p := by
  let x := oneMark a b (0,a)
  let y := oneMark a b (1,a)
  refine ⟨x,y,oneMark_split_equal a b c hab hac hbc _ _,?_⟩
  intro p hp hxy
  have hmark : p (1,a) = (0,a) := by
    have he := congrFun hxy (1,a)
    change (if (1,a) = (1,a) then b else a) = (if p (1,a)=(0,a) then b else a) at he
    by_contra hn
    simp [hn] at he
    exact hab he.symm
  have heven := splitStrong_preservesEvenBlock p hp a b c hab hac hbc 1 a
  rw [hmark] at heven
  simp at heven

/-- In particular, no coordinate-permutation group, or even set of coordinate
permutations, has the fission partition as its orbit partition. -/
theorem split_not_schurian (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ G : Set (Equiv.Perm (Fin 4 × α)), ∀ x y,
      splitLabel R x = splitLabel R y ↔ ∃ p ∈ G, y=x ∘ p := by
  rintro ⟨G,hG⟩
  obtain ⟨x,y,hxy,hn⟩ := sameCell_not_strongOrbit (R := R) a b c hab hac hbc
  obtain ⟨p,hp,he⟩ := (hG x y).mp hxy
  have hs : SplitStrong R p := fun w => ((hG w (w ∘ p)).mpr ⟨p,hp,rfl⟩).symm
  exact hn p hs he

/-- Conversely every admissible lifted move with an even block rotation fixes
every fission cell. Hence the exact group is the sign-product kernel. -/
theorem evenMove_splitStrong (m : Move α) (hm : m.Valid) (hj : m.shift=0 ∨ m.shift=2) :
    SplitStrong R m.place := by
  intro w
  have hre : Related w (w ∘ m.place) := ⟨m,hm,rfl⟩
  have heq : label w = label (w ∘ m.place) := Quotient.sound hre
  have hp0 : parity m.signed.2 = false := by
    rw [parity_rotation m.signed hm]
    change (m.shift == 1 || m.shift == 3) = false
    rcases hj with hj|hj <;> simp [hj]
  apply Prod.ext
  · exact heq.symm
  · change fourAlt (R := R) (w ∘ m.place) = fourAlt (R := R) w
    by_cases ht : Transversal w
    · let p : Fin 4 → Equiv.Perm α := fun b => Equiv.ofBijective _ (ht b)
      let q : Fin 4 → Equiv.Perm α := fun b => (m.reord b).trans (p (b-m.shift))
      have hw : w = wordOf p := rfl
      have hcomp : wordOf p ∘ m.place = wordOf q := rfl
      have hbits : (fun b => negBit (q b)) = act m.signed (fun b => negBit (p b)) := by
        funext b
        exact negBit_trans (m.reord b) (p (b-m.shift))
      rw [hw,hcomp,fourAlt_word_parity,fourAlt_word_parity,hbits,parity_act,hp0]
      simp
    · have h0 : fourAlt (R := R) w=0 := by
        by_contra hn
        exact ht ((fourAlt_nonzero w).mp hn)
      have h0' : fourAlt (R := R) (w ∘ m.place)=0 := by
        by_contra hn
        have ht' := (fourAlt_nonzero _).mp hn
        exact ht ((same_transversal_cell w).mp (heq.trans ((same_transversal_cell _).mpr ht')))
      rw [h0,h0']

theorem splitStrong_exact (p : Equiv.Perm (Fin 4 × α)) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SplitStrong R p ↔ ∃ m : Move α, m.Valid ∧ p=m.place ∧ (m.shift=0 ∨ m.shift=2) := by
  constructor
  · intro hp
    obtain ⟨m,hm,he⟩ := oldStrong_mem_goodPlaces p (splitStrong_oldStrong p hp) a b c hab hac hbc
    obtain ⟨j,hj,hr⟩ := splitStrong_evenRotation p hp a b c hab hac hbc
    have hs := hr 0 a
    rw [he] at hs
    change 0-m.shift=0-j at hs
    have hfin : ∀ i j : Fin 4, (0:Fin 4)-i=0-j → i=j := by decide
    exact ⟨m,hm,he,(hfin _ _ hs).symm ▸ hj⟩
  · rintro ⟨m,hm,rfl,hj⟩
    exact evenMove_splitStrong m hm hj

/-- Both even rotations really occur in the full coordinate automorphism
group, since each allowed binary sign pattern lifts to permutations. -/
theorem even_shift_realized (a b : α) (hab : a ≠ b) (j : Fin 4) (hj : j=0 ∨ j=2) :
    ∃ p : Equiv.Perm (Fin 4 × α), SplitStrong R p ∧ ∀ k i, (p (k,i)).1=k-j := by
  obtain ⟨v,hv⟩ := rotation_surjective j
  let q : Fin 4 → Equiv.Perm α := fun k => if v k then Equiv.swap a b else Equiv.refl α
  let m : Move α := ⟨j,q⟩
  have he : m.signed = (j,v) := by
    apply Prod.ext
    · rfl
    · funext k
      change negBit (q k) = v k
      cases hk : v k <;> simp [q,hk,negBit,Equiv.Perm.sign_swap hab]
  have hm : m.Valid := by
    change valid m.signed = true
    rw [he]
    exact hv
  exact ⟨m.place,evenMove_splitStrong m hm hj,fun _ _ => rfl⟩

/-- Split cells refine full coordinate histograms: equivalent words differ
only by a coordinate permutation. -/
theorem split_histogram_refines (x y : Wrd α) (hxy : splitLabel R x = splitLabel R y) :
    ∃ p : Equiv.Perm (Fin 4 × α), y=x ∘ p := by
  have h : label x = label y := congrArg Prod.fst hxy
  obtain ⟨m,_,he⟩ := Quotient.exact h
  exact ⟨m.place,he⟩

end Cameron.Blocks
