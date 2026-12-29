module
public import problems.lew_compound_laplacian.lean.FermionBits
@[expose] public section
namespace Lew.Fermion
open Bits

abbrev Wave (n : Nat) (R : Type) := Config n → R

def signed {R : Type} [Neg R] (b : Bool) (x : R) : R := if b then -x else x

def op {n R} [Zero R] [Neg R] (b : Bool) (i : Fin n) (ψ : Wave n R) : Wave n R :=
  fun x => if x i = b then signed (signBit i x) (ψ (flip i x)) else 0

def star {n R} [Neg R] (ψ : Wave n R) : Wave n R :=
  fun x => signed (gaugeBit x) (ψ (comp x))

def mask {n R} [Zero R] (P : Config n → Bool) (ψ : Wave n R) : Wave n R :=
  fun x => if P x then ψ x else 0

section
variable {R : Type} [Zero R] [Neg R] (hz : -(0:R) = 0) (hn : ∀ x : R, - - x = x)

include hz in
theorem signed_zero (b : Bool) : signed b (0 : R) = 0 := by cases b <;> simp [signed,hz]
omit [Zero R] in
include hn in
theorem signed_twice (a b : Bool) (v : R) :
    signed a (signed b v) = signed (Bool.xor a b) v := by
  cases a <;> cases b <;> simp [signed,hn]
omit [Zero R] in
include hn in
theorem signed_not (a : Bool) (v : R) : signed (!a) v = -signed a v := by
  cases a <;> simp [signed,hn]

include hz hn in
/-- Every mixed pair of creation/annihilation operators on distinct coordinates anticommutes. -/
theorem op_anti {n} (b c : Bool) {i j : Fin n} (h : i ≠ j) (ψ : Wave n R) (x : Config n) :
    op b i (op c j ψ) x = - op c j (op b i ψ) x := by
  simp only [op,flip_off _ h,flip_off _ (Ne.symm h),signBit_flip,flip_comm j i x]
  by_cases hi : x i = b <;> by_cases hj : x j = c
  · simp only [hi,hj,ite_true,signed_twice hn]
    rw [← signed_not hn]
    congr 1
    have H : (i.val < j.val ∧ ¬j.val < i.val) ∨ (j.val < i.val ∧ ¬i.val < j.val) := by
      have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
      omega
    rcases H with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · have h1 : i<j := hl; have h2 : ¬ j<i := hr
      simp only [h1,h2,decide_true,decide_false]
      cases signBit i x <;> cases signBit j x <;> rfl
    · have h1 : j<i := hl; have h2 : ¬ i<j := hr
      simp only [h1,h2,decide_true,decide_false]
      cases signBit i x <;> cases signBit j x <;> rfl
  all_goals simp [hi,hj,signed_zero hz,hz]

include hn in
/-- On one coordinate the opposite operators compose to the exact occupation projector. -/
theorem op_diag {n} (b : Bool) (i : Fin n) (ψ : Wave n R) (x : Config n) :
    op b i (op (!b) i ψ) x = if x i = b then ψ x else 0 := by
  by_cases hi : x i = b
  · simp only [op,hi,ite_true,flip_at,signBit_flip,Fin.lt_irrefl,decide_false,
      Bool.xor_false,flip_twice]
    cases signBit i x <;> simp [signed,hn]
  · simp [op,hi]

include hz hn in
/-- Signed particle-hole transformation exchanges annihilation with creation without a
site-dependent factor: the alternating-site gauge cancels the complemented prefix sign. -/
theorem star_op {n} (b : Bool) (i : Fin n) (ψ : Wave n R) (x : Config n) :
    star (op b i ψ) x = op (!b) i (star ψ) x := by
  simp only [star,op,signBit_comp,gaugeBit_flip,comp_flip]
  by_cases h : x i = !b
  · have hc : comp x i = b := by simp [comp,h]
    simp only [hc,h,ite_true,signed_twice hn]
    congr 1
    cases gaugeBit x <;> cases signBit i x <;> cases oddBit i.val <;> rfl
  · have hc : comp x i ≠ b := by
      cases he : x i <;> cases b <;> simp_all [comp]
    simp [hc,h,signed_zero hz]

include hz in
/-- A measurement mask depending only on other coordinates commutes with either operator. -/
theorem mask_op {n} (P : Config n → Bool) (b : Bool) (i : Fin n)
    (hi : ∀ x, P (flip i x) = P x) (ψ : Wave n R) (x : Config n) :
    mask P (op b i ψ) x = op b i (mask P ψ) x := by
  simp only [mask,op,hi]
  cases P x <;> by_cases hx : x i = b <;> simp [hx,signed_zero hz]

/-- Any cylinder event on the measured coordinates is invariant under a free flip. -/
theorem mask_free {n} (P : Config n → Bool) (U : Fin n → Prop)
    (dep : ∀ x y, (∀ j, ¬ U j → x j = y j) → P x = P y) {i : Fin n} (hi : U i)
    (x : Config n) : P (flip i x) = P x := by
  apply dep; intro j hj
  apply flip_off
  intro e; subst j; contradiction

end
end Lew.Fermion
