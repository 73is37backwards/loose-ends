module

public import problems.eberhard_nonschurian_cameron.lean.Fission
public import problems.eberhard_nonschurian_cameron.lean.SignedGroup

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Blocks
open Cameron.Signed
variable {α : Type*} [Fintype α] [DecidableEq α]

def negBit (p : Equiv.Perm α) : Bool := decide (p.sign = -1)

@[simp] theorem negBit_refl : negBit (Equiv.refl α) = false := by simp [negBit]
@[simp] theorem negBit_symm (p : Equiv.Perm α) : negBit p.symm = negBit p := by simp [negBit]
theorem negBit_trans (p q : Equiv.Perm α) :
    negBit (p.trans q) = (negBit p ^^ negBit q) := by
  rcases Int.units_eq_one_or p.sign with hp|hp <;>
    rcases Int.units_eq_one_or q.sign with hq|hq <;>
    simp [negBit, Equiv.Perm.sign_trans, hp, hq]

structure Move (α : Type*) where
  shift : Fin 4
  reord : Fin 4 → Equiv.Perm α

def Move.signed (m : Move α) : Element := (m.shift, fun i => negBit (m.reord i))
def Move.Valid (m : Move α) : Prop := valid m.signed = true

def Move.place (m : Move α) : Equiv.Perm (Fin 4 × α) where
  toFun := fun (b,i) => (b-m.shift, m.reord b i)
  invFun := fun (b,i) => (b+m.shift, (m.reord (b+m.shift)).symm i)
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

def Move.id : Move α := ⟨0,fun _ => Equiv.refl _⟩
def Move.chain (n m : Move α) : Move α :=
  ⟨n.shift+m.shift,fun b => (n.reord b).trans (m.reord (b-n.shift))⟩
def Move.rev (m : Move α) : Move α :=
  ⟨0-m.shift,fun b => (m.reord (b+m.shift)).symm⟩

theorem Move.signed_chain (n m : Move α) :
    (n.chain m).signed = comp n.signed m.signed := by
  apply Prod.ext

  · rfl

  · funext b; exact negBit_trans _ _

theorem Move.signed_rev (m : Move α) : m.rev.signed = inv m.signed := by
  apply Prod.ext

  · rfl

  · funext b; exact negBit_symm _

theorem Move.valid_id : (Move.id : Move α).Valid := by
  have h : (Move.id : Move α).signed = unit := by
    apply Prod.ext

    · rfl

    · funext i; exact negBit_refl
  change valid _ = true; rw [h]; exact unit_valid

theorem Move.valid_chain {n m : Move α} (hn : n.Valid) (hm : m.Valid) : (n.chain m).Valid := by
  change valid _ = true; rw [n.signed_chain m]; exact comp_valid _ _ hn hm

theorem Move.valid_rev {m : Move α} (hm : m.Valid) : m.rev.Valid := by
  change valid _ = true; rw [m.signed_rev]; exact inverse_valid _ hm

omit [Fintype α] [DecidableEq α] in
theorem Move.place_id : (Move.id : Move α).place = Equiv.refl _ := by
  ext ⟨b,i⟩ <;> simp [Move.place,Move.id]

omit [Fintype α] [DecidableEq α] in
theorem Move.place_chain (n m : Move α) : (n.chain m).place = n.place.trans m.place := by
  ext ⟨b,i⟩ <;> simp [Move.place, Move.chain, sub_sub, add_comm]

omit [Fintype α] [DecidableEq α] in
theorem Move.place_rev (m : Move α) : m.rev.place = m.place.symm := by
  ext ⟨b,i⟩ <;> simp [Move.place,Move.rev]

abbrev Wrd (α : Type*) := Fin 4 × α → α

def Related (x y : Wrd α) : Prop := ∃ m : Move α, m.Valid ∧ y = x ∘ m.place

def orbitSetoid (α : Type*) [Fintype α] [DecidableEq α] : Setoid (Wrd α) where
  r := Related
  iseqv := {
    refl := by intro x; exact ⟨Move.id, Move.valid_id, by rw [Move.place_id]; rfl⟩
    symm := by
      rintro x _ ⟨m,hm,rfl⟩
      exact ⟨m.rev,m.valid_rev hm,by rw [m.place_rev]; funext z; simp⟩
    trans := by
      rintro x _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
      exact ⟨n.chain m,Move.valid_chain hn hm,by rw [Move.place_chain]; rfl⟩ }

def label (x : Wrd α) := Quotient.mk (orbitSetoid α) x

def goodPlaces (α : Type*) [Fintype α] [DecidableEq α] : Set (Equiv.Perm (Fin 4 × α)) :=
  {g | ∃ m : Move α, m.Valid ∧ g = m.place}

theorem orbitLabel : OrbitLabel (label (α := α)) (goodPlaces α) := by
  intro x y
  change Quotient.mk (orbitSetoid α) x = Quotient.mk (orbitSetoid α) y ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨m,hm,hxy⟩; exact ⟨m.place,⟨m,hm,rfl⟩,hxy⟩
  · rintro ⟨_,⟨m,hm,rfl⟩,hxy⟩; exact ⟨m,hm,hxy⟩

def wordOf (p : Fin 4 → Equiv.Perm α) : Wrd α := fun (b,i) => p b i

def identityWord (α : Type*) := wordOf (fun _ => Equiv.refl α)

theorem wordOf_related (p q : Fin 4 → Equiv.Perm α) : Related (wordOf p) (wordOf q) := by
  obtain ⟨⟨j,s⟩,hs,eq⟩ := transitive (fun b => negBit (p b)) (fun b => negBit (q b))
  let m : Move α := ⟨j,fun b => (q b).trans (p (b-j)).symm⟩
  refine ⟨m,?_,?_⟩
  · have h : m.signed = (j,s) := by
      apply Prod.ext <;> try rfl
      funext b
      have hb := congrFun eq b
      change (s b ^^ negBit (p (b-j))) = negBit (q b) at hb
      change negBit ((q b).trans (p (b-j)).symm) = s b
      rw [negBit_trans,negBit_symm,← hb, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    change valid _ = true; rw [h]; exact hs
  · funext ⟨b,i⟩; simp [m,Move.place,wordOf]

def Transversal (x : Wrd α) := ∀ b, Function.Bijective (fun i => x (b,i))

theorem same_transversal_cell (x : Wrd α) :
    label x = label (identityWord α) ↔ Transversal x := by
  change (Quotient.mk (orbitSetoid α) x = Quotient.mk (orbitSetoid α) _) ↔ _
  rw [Quotient.eq]
  constructor
  · intro h
    obtain ⟨m,_,he⟩ := (orbitSetoid α).symm h
    intro b
    rw [he]; exact (m.reord b).bijective
  · intro h
    let p : Fin 4 → Equiv.Perm α := fun b => Equiv.ofBijective _ (h b)
    have hx : x = wordOf p := by rfl
    rw [hx]
    exact wordOf_related _ _

end Cameron.Blocks

