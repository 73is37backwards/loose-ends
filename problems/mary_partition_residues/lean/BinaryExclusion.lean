module

public import problems.mary_partition_residues.lean.MaryBlock

@[expose] public section

namespace BinaryPartition
open EvenAry

variable {B : ℕ→ℕ}
variable (h0 : B 0=1) (hstep : ∀ t,B (t+1)=B t+B ((t+1)/2))
include h0 hstep

theorem block_even_positive (t : ℕ) (ht : 0<t) : B t%2=0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t=1
    · subst t
      rw [show (1:ℕ)=0+1 by decide,hstep,h0]
    · have h1 : 0<t-1 := by omega
      have h2 : 0<t/2 := by omega
      have hB := ih (t-1) (by omega) h1
      have hC := ih (t/2) (by omega) h2
      have he : B t=B (t-1)+B (t/2) := by
        have h := hstep (t-1)
        rw [show t-1+1=t by omega] at h
        exact h
      rw [he,Nat.add_mod,hB,hC]

theorem prefix_odd_positive (t : ℕ) (ht : 0<t) : Prefix B t%2=1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [prefix_succ,Nat.add_mod]
    by_cases h : t=0
    · subst t
      simp [Prefix,h0]
    · rw [ih (by omega),block_even_positive h0 hstep t (by omega)]

theorem block_plus_prefix_odd (t : ℕ) : (B t+Prefix B t)%2=1 := by
  by_cases h : t=0
  · subst t; simp [h0,Prefix]
  · rw [Nat.add_mod,block_even_positive h0 hstep t (by omega),prefix_odd_positive h0 hstep t (by omega)]

omit h0 in
theorem prefix_double_mod4 (t : ℕ) : Prefix B (2*t)%4=(3*Prefix B t)%4 := by
  induction t with
  | zero => simp [Prefix]
  | succ t ih =>
    rw [prefix_block (m:=2) (by decide) hstep,prefix_succ]
    have htri : tri 2=3 := by decide
    rw [htri]
    omega

omit h0 in
theorem block_quad_mod8 (t : ℕ) : B (4*t)%8=B t%8 := by
  rw [show 4*t=2*(2*t) by ring,block_base (m:=2) (by decide) hstep,block_base (m:=2) (by decide) hstep]
  have h := prefix_double_mod4 hstep t
  omega

theorem block_odd_mod4 (t : ℕ) : B (2*t+1)%4=2 := by
  rw [digit (m:=2) (by decide) hstep t 1 (by decide)]
  have h := block_plus_prefix_odd h0 hstep t
  omega

theorem block_twice_odd_mod8 (t : ℕ) : B (4*t+2)%8=4 := by
  rw [show 4*t+2=2*(2*t+1) by ring,block_base (m:=2) (by decide) hstep,
    digit (m:=2) (by decide) hstep t 1 (by decide),prefix_succ,
    block_base (m:=2) (by decide) hstep]
  have h := prefix_double_mod4 hstep t
  have hh := block_plus_prefix_odd h0 hstep t
  omega

theorem block_not_divisible8 (t : ℕ) (ht : 0<t) : B t%8≠0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h
    · have ht' : 0<t/4 := by omega
      rw [show t=4*(t/4) by omega,block_quad_mod8 hstep]
      exact ih (t/4) (by omega) ht'
    · have hh := block_odd_mod4 h0 hstep (t/2)
      rw [show 2*(t/2)+1=t by omega] at hh
      omega
    · have hh := block_twice_odd_mod8 h0 hstep (t/4)
      rw [show 4*(t/4)+2=t by omega] at hh
      omega
    · have hh := block_odd_mod4 h0 hstep (t/2)
      rw [show 2*(t/2)+1=t by omega] at hh
      omega

omit h0 hstep in
/-- Churchhouse's classical obstruction (1969), for the literal partition count. -/
theorem actual_binary_exclusion (n : ℕ) (hn : 2≤n) :
    Mary.b 2 (by decide) n%2=0 ∧ Mary.b 2 (by decide) n%8≠0 := by
  rw [Mary.block_eq_div]
  exact ⟨block_even_positive (Mary.block_zero 2 (by decide)) (Mary.block_succ 2 (by decide)) _ (by omega),
    block_not_divisible8 (Mary.block_zero 2 (by decide)) (Mary.block_succ 2 (by decide)) _ (by omega)⟩

end BinaryPartition
