module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 3000000

namespace FreimanLocal

open Finset

def FourValid (a b c d : ℕ) : Prop :=
  a ≠ b ∧ a ≠ b+c ∧ a ≠ b+c+d ∧
  a+b ≠ c ∧ a+b ≠ c+d ∧ a+b+c ≠ d ∧
  b ≠ c ∧ b ≠ c+d ∧ b+c ≠ d ∧ c ≠ d

def pot (a b c : ℕ) : ℤ :=
  if (a,b,c) ∈ ([(2,4,1),(4,1,2)] : List (ℕ×ℕ×ℕ)) then -2
  else if (a,b,c) ∈ ([(1,2,4),(1,4,1),(2,1,2),(2,4,2),(4,2,1)] : List (ℕ×ℕ×ℕ)) then -1
  else 0

theorem pot_bounds (a b c : ℕ) : -2 ≤ pot a b c ∧ pot a b c ≤ 0 := by
  unfold pot
  split_ifs <;> omega

instance fourDecidable (a b c d : ℕ) : Decidable (FourValid a b c d) := by
  unfold FourValid
  infer_instance

set_option maxRecDepth 100000 in
private theorem small_certificate :
    ∀ a b c d : Fin 11, 0<a.val → 0<b.val → 0<c.val → 0<d.val →
    FourValid a.val b.val c.val d.val →
    (9:ℤ)+pot b.val c.val d.val-pot a.val b.val c.val ≤ (a.val:ℤ)+b.val+c.val+d.val := by
  decide

theorem potential_certificate (a b c d : ℕ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (hv : FourValid a b c d) :
    (9:ℤ)+pot b c d-pot a b c ≤ (a:ℤ)+b+c+d := by
  have H := pot_bounds a b c
  have H' := pot_bounds b c d
  by_cases hs : 11≤a+b+c+d
  · omega
  · exact small_certificate ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ha hb hc hd hv

#print axioms potential_certificate
end FreimanLocal

