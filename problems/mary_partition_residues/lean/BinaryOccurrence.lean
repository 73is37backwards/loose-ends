module

public import problems.mary_partition_residues.lean.BinaryFinal

@[expose] public section

namespace EvenAry.Truncated.MixedSetup

/-- Only the two initial indices have odd binary partition counts. -/
theorem binary_initial_one (n : ℕ) (hn : n<2) : Mary.b 2 (by decide) n=1 := by
  rw [Mary.block_eq_div,show n/2=0 by omega,Mary.block_zero]

theorem binary_initial_exact (n : ℕ) : Mary.b 2 (by decide) n=1 ↔ n<2 := by
  constructor
  · intro hn
    by_contra! h
    obtain ⟨h2,_⟩ := BinaryPartition.actual_binary_exclusion n h
    rw [hn] at h2
    contradiction
  · exact binary_initial_one n

theorem binary_occurs_iff (a r : ℕ) (hrB : r<2^(a+1)) :
    (∃ n : ℕ,Mary.b 2 (by decide) n%2^(a+1)=r) ↔
      (r=1 ∨ (2∣r ∧ (a<2 ∨ r%8≠0))) := by
  have hpos : 1<2^(a+1) := by
    rw [pow_succ]
    have h : 0<2^a := by positivity
    omega
  constructor
  · rintro ⟨n,hn⟩
    by_cases h : n<2
    · left
      rw [binary_initial_one n h,Nat.mod_eq_of_lt hpos] at hn
      exact hn.symm
    · right
      obtain ⟨h2,h8⟩ := BinaryPartition.actual_binary_exclusion n (by omega)
      have hd2 : 2∣2^(a+1) := pow_dvd_pow 2 (by omega : 1≤a+1)
      have he2 := congrArg (·%2) hn
      rw [Nat.mod_mod_of_dvd _ hd2,h2] at he2
      refine ⟨Nat.dvd_of_mod_eq_zero he2.symm,?_⟩
      by_cases ha : a<2
      · exact Or.inl ha
      · right
        have hd8 : 8∣2^(a+1) := by
          change 2^3∣2^(a+1)
          exact pow_dvd_pow 2 (by omega)
        have he8 := congrArg (·%8) hn
        rw [Nat.mod_mod_of_dvd _ hd8] at he8
        exact fun hz => h8 (he8.trans hz)
  · rintro (h|⟨hr,hr8⟩)
    · exact ⟨0,by rw [Mary.b_zero,Nat.mod_eq_of_lt hpos,h]⟩
    · obtain ⟨n,_,hn⟩ := actual_binary_all a r 0 hrB hr hr8
      exact ⟨n,hn⟩

theorem binary_recur_mod_one (r : ℕ) :
    (∀ K : ℕ, ∃ n>K,Mary.b 2 (by decide) n%1=r) ↔ r=0 := by
  constructor
  · intro h
    obtain ⟨n,_,hn⟩ := h 0
    rw [Nat.mod_one] at hn
    exact hn.symm
  · rintro rfl K
    exact ⟨K+1,by omega,Nat.mod_one _⟩

end EvenAry.Truncated.MixedSetup
