module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

namespace Cameron.Signed

abbrev SignWord := Fin 4 → Bool
abbrev Element := Fin 4 × SignWord

def firstCheck (v : SignWord) : Bool := v 0 ^^ v 2
def secondCheck (v : SignWord) : Bool := v 1 ^^ v 3

def valid (g : Element) : Bool :=
  (firstCheck g.2 == (g.1 == 1 || g.1 == 2)) &&
  (secondCheck g.2 == (g.1 == 2 || g.1 == 3))

def parity (v : SignWord) : Bool := firstCheck v ^^ secondCheck v

def act (g : Element) (v : SignWord) : SignWord := fun i => g.2 i ^^ v (i - g.1)

def comp (g h : Element) : Element := (g.1 + h.1, act g h.2)

def zeroWord : SignWord := fun _ => false

def unit : Element := (0, zeroWord)

def inv (g : Element) : Element := (0-g.1, fun i => g.2 (i+g.1))

def y : Element := (1, fun i => i == 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- The kernel of block rotation is precisely the opposite-pair sign subgroup. -/
theorem valid_pure_sign (v : SignWord) :
    valid (0,v) = true ↔ v 0 = v 2 ∧ v 1 = v 3 := by
  revert v
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem unit_valid : valid unit = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem y_valid : valid y = true := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Exhaustive, kernel-checked closure of the 16 allowed signed rotations. -/
theorem comp_valid (g h : Element) (hg : valid g = true) (hh : valid h = true) :
    valid (comp g h) = true := by
  revert g h
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem inverse_valid (g : Element) (hg : valid g = true) : valid (inv g) = true := by
  revert g
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem inverse_comp (g : Element) : comp (inv g) g = unit := by
  revert g
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem comp_inverse (g : Element) : comp g (inv g) = unit := by
  revert g
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem act_comp (g h : Element) (v : SignWord) : act (comp g h) v = act g (act h v) := by
  funext i
  have hs : ∀ a b c : Fin 4, c-(a+b)=c-a-b := by decide
  change ((g.2 i ^^ h.2 (i-g.1)) ^^ v (i-(g.1+h.1))) = (g.2 i ^^ (h.2 (i-g.1) ^^ v ((i-g.1)-h.1)))
  rw [hs, Bool.xor_assoc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Each of the four block rotations occurs. -/
theorem rotation_surjective (j : Fin 4) : ∃ v : SignWord, valid (j,v) = true := by
  revert j
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- All 16 sign words form a single orbit under the admissible signed rotations. -/
theorem transitive (v w : SignWord) : ∃ g : Element, valid g = true ∧ act g v = w := by
  revert v w
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- The sign-product character equals parity of the block rotation. -/
theorem parity_rotation (g : Element) (hg : valid g = true) :
    parity g.2 = (g.1 == 1 || g.1 == 3) := by
  revert g
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem parity_act (g : Element) (v : SignWord) : parity (act g v) = (parity g.2 ^^ parity v) := by
  revert g v
  decide

end Cameron.Signed
