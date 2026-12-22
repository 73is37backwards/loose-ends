module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
namespace Sixary

def Prefix (B : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, B i

variable {B : ℕ → ℕ}
variable (h0 : B 0 = 1) (hstep : ∀ t, B (t+1) = B t + B ((t+1)/6))

theorem prefix_succ (n : ℕ) : Prefix B (n+1)=Prefix B n+B n := by
  unfold Prefix
  rw [sum_range_succ]

include hstep

theorem add_digit (t r : ℕ) (hr : r<6) :
    B (6*t+r)=B (6*t)+r*B t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r<6 := by omega
    have hdiv : ((6*t+r)+1)/6=t := by omega
    rw [show 6*t+(r+1)=6*t+r+1 by omega,hstep,hdiv,ih hr']
    ring

theorem block_base (t : ℕ) : B (6*t)=6*Prefix B t+B t := by
  induction t with
  | zero => simp [Prefix]
  | succ t ih =>
    rw [show 6*(t+1)=(6*t+5)+1 by omega,hstep,
      show (6*t+5+1)/6=t+1 by omega,
      add_digit hstep t 5 (by decide),ih,prefix_succ]
    ring

theorem digit (t r : ℕ) (hr : r<6) :
    B (6*t+r)=6*Prefix B t+(r+1)*B t := by
  rw [add_digit hstep t r hr,block_base hstep]
  ring

theorem prefix_block (t : ℕ) :
    Prefix B (6*(t+1))=Prefix B (6*t)+36*Prefix B t+21*B t := by
  rw [show 6*(t+1)=6*t+1+1+1+1+1+1 by omega]
  repeat rw [prefix_succ]
  rw [show 6*t+1+1+1+1+1=6*t+5 by omega,
      show 6*t+1+1+1+1=6*t+4 by omega,
      show 6*t+1+1+1=6*t+3 by omega,
      show 6*t+1+1=6*t+2 by omega]
  rw [digit hstep t 5 (by decide),digit hstep t 4 (by decide),
      digit hstep t 3 (by decide),digit hstep t 2 (by decide),
      digit hstep t 1 (by decide),show B (6*t)=6*Prefix B t+B t from block_base hstep t]
  ring

theorem prefix_even_block (t : ℕ) : Prefix B (6*t)%2=Prefix B t%2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prefix_block hstep,prefix_succ]
    omega

theorem prefix_even_four (t : ℕ) : Prefix B (6*t+4)%2=Prefix B t%2 := by
  rw [show 6*t+4=6*t+1+1+1+1 by omega]
  repeat rw [prefix_succ]
  rw [show 6*t+1+1+1=6*t+3 by omega,
      show 6*t+1+1=6*t+2 by omega]
  rw [digit hstep t 3 (by decide),digit hstep t 2 (by decide),
      digit hstep t 1 (by decide),block_base hstep]
  have h := prefix_even_block hstep t
  omega

omit hstep

theorem unit_digit {r a s : ℕ} (hr : r<6)
    (hu : (6*s+(r+1)*a)%6=1 ∨ (6*s+(r+1)*a)%6=5) :
    (r=0 ∨ r=4) ∧ (a%6=1 ∨ a%6=5) := by
  interval_cases r <;> omega

include h0 hstep

theorem unit_invariant (n : ℕ) :
    (B n%6=1 ∨ B n%6=5) → B n%4=1 ∧ Prefix B n%2=0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hu
    by_cases hn : n=0
    · subst n
      simp [h0,Prefix]
    · let t := n/6
      let r := n%6
      have ht : t<n := by dsimp [t]; omega
      have hr : r<6 := by dsimp [r]; omega
      have heq : n=6*t+r := by dsimp [t,r]; omega
      have hB := digit hstep t r hr
      rw [← heq] at hB
      have hunit := unit_digit hr (hB ▸ hu)
      obtain ⟨hb4,hs2⟩ := ih t ht hunit.2
      rcases hunit.1 with hR|hR
      · have ht' : n=6*t := by omega
        have hpre := prefix_even_block hstep t
        rw [← ht'] at hpre
        refine ⟨?_,by omega⟩
        rw [hB,hR]
        omega
      · have ht' : n=6*t+4 := by omega
        have hpre := prefix_even_four hstep t
        rw [← ht'] at hpre
        refine ⟨?_,by omega⟩
        rw [hB,hR]
        omega

theorem excluded (n : ℕ) : B n%12≠7 ∧ B n%12≠11 := by
  constructor <;> intro hh
  · have hu : B n%6=1 := by omega
    have h := (unit_invariant h0 hstep n (Or.inl hu)).1
    omega
  · have hu : B n%6=5 := by omega
    have h := (unit_invariant h0 hstep n (Or.inr hu)).1
    omega



omit h0

theorem scale (t : ℕ) : B (36*t)%12=B t%12 := by
  have h1 := block_base hstep (6*t)
  have h2 := block_base hstep t
  have hs := prefix_even_block hstep t
  rw [show 6*(6*t)=36*t by omega] at h1
  omega

theorem iterate_scale (t k : ℕ) : B (36^k*t)%12=B t%12 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,scale hstep,ih]

def seqCalc : ℕ → ℕ
  | 0 => 1
  | n+1 => seqCalc n + seqCalc ((n+1)/6)
termination_by n => n
decreasing_by all_goals omega

include h0

theorem calc_eq (n : ℕ) : B n=seqCalc n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa [seqCalc] using h0
    | succ n =>
      rw [hstep,seqCalc]
      have hlt : (n+1)/6<n+1 := by omega
      rw [ih n (by omega),ih ((n+1)/6) hlt]

theorem residue_witness {r : ℕ} (hr : r<12) (h7 : r≠7) (h11 : r≠11) :
    ∃ t, 0<t ∧ B t%12=r := by
  interval_cases r
  · exact ⟨8, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨28, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨1, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨2, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨3, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨4, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨5, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · contradiction
  · exact ⟨6, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨12, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · exact ⟨7, by decide, by rw [calc_eq h0 hstep]; norm_num [seqCalc]⟩
  · contradiction

theorem unbounded_residues {r : ℕ} (hr : r<12) (h7 : r≠7) (h11 : r≠11)
    (N : ℕ) : ∃ t≥N, B t%12=r := by
  obtain ⟨t,ht,hres⟩ := residue_witness h0 hstep hr h7 h11
  refine ⟨36^N*t,?_,by rw [iterate_scale hstep,hres]⟩
  have hpow : N≤36^N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ]
      have hp : 0<36^N := Nat.pow_pos (by decide)
      omega
  have ht1 : 1≤t := by omega
  exact le_trans hpow (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (36^N) ht1)



omit h0 hstep

/-- The standard increment recurrence for partitions into powers of six. -/
def PartitionRecurrence (b : ℕ → ℕ) : Prop :=
  b 0=1 ∧ ∀ n, b (n+1)=b n+(if (n+1)%6=0 then b ((n+1)/6) else 0)

def blockCount (b : ℕ → ℕ) (t : ℕ) : ℕ := b (6*t)

theorem const_blocks {b : ℕ → ℕ} (h : PartitionRecurrence b) (t r : ℕ) (hr:r<6) :
    b (6*t+r)=b (6*t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmod : (6*t+r+1)%6≠0 := by omega
    have hr' : r<6 := by omega
    rw [show 6*t+(r+1)=6*t+r+1 by omega,h.2,ite_eq_right hmod,add_zero,ih hr']

theorem b_as_B {b : ℕ → ℕ} (h : PartitionRecurrence b) (n : ℕ) :
    b n=blockCount b (n/6) := by
  unfold blockCount
  conv_lhs => rw [show n=6*(n/6)+n%6 by omega]
  exact const_blocks h (n/6) (n%6) (by omega)

theorem blockCount_zero {b : ℕ → ℕ} (h : PartitionRecurrence b) :
    blockCount b 0=1 := by simpa [blockCount] using h.1

theorem blockCount_step {b : ℕ → ℕ} (h : PartitionRecurrence b) (t : ℕ) :
    blockCount b (t+1)=blockCount b t+blockCount b ((t+1)/6) := by
  unfold blockCount
  rw [show 6*(t+1)=(6*t+5)+1 by omega,h.2,
    ite_eq_left (show (6*t+5+1)%6=0 by omega),
    show (6*t+5+1)/6=t+1 by omega,const_blocks h t 5 (by decide)]
  have heq := b_as_B h (t+1)
  exact congrArg (b (6*t)+·) heq

theorem b_excluded {b : ℕ → ℕ} (h : PartitionRecurrence b) (n : ℕ) :
    b n%12≠7 ∧ b n%12≠11 := by
  rw [b_as_B h]
  exact excluded (blockCount_zero h) (blockCount_step h) (n/6)

theorem b_unbounded_residues {b : ℕ → ℕ} (h : PartitionRecurrence b)
    {r : ℕ} (hr:r<12) (h7:r≠7) (h11:r≠11) (N:ℕ) :
    ∃ n≥N, b n%12=r := by
  obtain ⟨t,ht,heq⟩ := unbounded_residues (blockCount_zero h) (blockCount_step h) hr h7 h11 N
  exact ⟨6*t,by omega,heq⟩

end Sixary
