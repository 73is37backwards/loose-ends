module

public import problems.mary_partition_residues.lean.MaryBlock
public import problems.mary_partition_residues.lean.SixaryResidues
public import problems.mary_partition_residues.lean.EvenAryAllResidues
public import problems.mary_partition_residues.lean.EvenAryBinary

@[expose] public section

namespace Mary
/-- Every residue modulo twice an even base at least four, other than six,
occurs at arbitrarily large arguments of the actual partition-count function. -/
theorem actual_even_residues (v : ℕ) (hv2 : 2≤v) (hv3 : v≠3)
    {r : ℕ} (hr : r<4*v) (N : ℕ) :
    ∃ n>N, b (2*v) (by omega) n % (4*v)=r := by
  obtain ⟨t,ht,htmod⟩ := EvenAry.all_residues
    (block_zero (2*v) (by omega)) hv2 hv3 (block_succ (2*v) (by omega)) hr N
  refine ⟨2*v*t,?_,htmod⟩
  have hm : 1≤2*v := by omega
  have hmul := Nat.mul_le_mul_right t hm
  omega

/-- Binary partition counts are odd exactly at indices zero and one. -/
theorem binary_actual_odd_only_initial (n : ℕ) :
    b 2 (by decide) n % 2 = 1 ↔ n<2 := by
  rw [block_eq_div]
  by_cases h : n<2
  · have hh : n/2=0 := by omega
    simp [h,hh,block_zero]
  · have hpos : 0<n/2 := by omega
    have hh := EvenAry.binary_even (block_zero 2 (by decide)) (block_succ 2 (by decide)) _ hpos
    simp [h,hh]

theorem binary_actual_one (n : ℕ) : b 2 (by decide) n % 4=1 ↔ n<2 := by
  constructor
  · intro hn
    apply (binary_actual_odd_only_initial n).1
    omega
  · intro hn
    rw [block_eq_div,show n/2=0 by omega,block_zero]

theorem binary_actual_ne_three (n : ℕ) : b 2 (by decide) n % 4≠3 := by
  intro hn
  have h := (binary_actual_odd_only_initial n).1 (by omega)
  have := (binary_actual_one n).2 h
  omega

/-- Both even residues modulo four occur arbitrarily far. -/
theorem binary_actual_unbounded {r : ℕ} (hr : r=0 ∨ r=2) (N : ℕ) :
    ∃ n>N, b 2 (by decide) n %4=r := by
  obtain ⟨t,ht,htmod⟩ := EvenAry.binary_unbounded
    (block_zero 2 (by decide)) (block_succ 2 (by decide)) r hr N
  exact ⟨2*t,by omega,htmod⟩

theorem actual_six_excluded (n : ℕ) :
    b 6 (by decide) n%12≠7 ∧ b 6 (by decide) n%12≠11 :=
  Sixary.b_excluded ⟨b_zero 6 (by decide), b_succ 6 (by decide)⟩ n

theorem actual_six_unbounded {r : ℕ} (hr : r<12) (h7 : r≠7) (h11 : r≠11) (N : ℕ) :
    ∃ n>N, b 6 (by decide) n%12=r := by
  obtain ⟨n,hn,heq⟩ := Sixary.b_unbounded_residues
    ⟨b_zero 6 (by decide), b_succ 6 (by decide)⟩ hr h7 h11 (N+1)
  exact ⟨n,by omega,heq⟩

end Mary
