module

public import problems.mary_partition_residues.lean.BinaryActualFinish
public import problems.mary_partition_residues.lean.BinaryHighTrace
public import problems.mary_partition_residues.lean.BinaryExclusion

@[expose] public section

namespace EvenAry.Truncated.MixedSetup

theorem actual_binary_large (a : ℕ) (ha : 4≤a) (r K : ℕ) (hr : 2∣r) (hr8 : r%8≠0) :
    ∃ n>K,(Mary.b 2 (by decide) n:ZMod (2^(a+1)))=(r:ZMod (2^(a+1))) := by
  obtain ⟨D⟩ := exists_mixed_setup 2 1 a 1 (by decide) ⟨1,rfl⟩ ⟨1,rfl⟩ ⟨0,rfl⟩
    (by omega) (by decide) (by decide)
  obtain ⟨h0,h1,h2,h3⟩ := D.bin_terminal_values ha
  exact D.binary_coverage_low ha (D.binSeed_alpha ha) (D.binSeed_beta ha) h0 h1 h2 h3 r K hr hr8

theorem binary_reduce {a A r R K : ℕ} (hA : a≤A) (hR : R%2^(a+1)=r)
    (h : ∃ n>K,(Mary.b 2 (by decide) n:ZMod (2^(A+1)))=(R:ZMod (2^(A+1)))) :
    ∃ n>K,Mary.b 2 (by decide) n%2^(a+1)=r := by
  obtain ⟨n,hn,heq⟩ := h
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
  have hm' := hm.of_dvd (pow_dvd_pow 2 (by omega : a+1≤A+1))
  rw [Nat.ModEq,hR] at hm'
  exact ⟨n,hn,hm'⟩

theorem actual_binary_all (a r K : ℕ) (hrB : r<2^(a+1)) (hr : 2∣r)
    (hr8 : a<2 ∨ r%8≠0) :
    ∃ n>K,Mary.b 2 (by decide) n%2^(a+1)=r := by
  by_cases ha : a<2
  · interval_cases a
    · norm_num at hrB
      have : r=0 := by omega
      subst r
      exact binary_reduce (a:=0) (A:=4) (R:=2) (by decide) (by decide)
        (actual_binary_large 4 (by decide) 2 K (by decide) (by decide))
    · norm_num at hrB
      rcases (show r=0 ∨ r=2 by omega) with h|h
      · subst r
        exact binary_reduce (a:=1) (A:=4) (R:=4) (by decide) (by decide)
          (actual_binary_large 4 (by decide) 4 K (by decide) (by decide))
      · subst r
        exact binary_reduce (a:=1) (A:=4) (R:=2) (by decide) (by decide)
          (actual_binary_large 4 (by decide) 2 K (by decide) (by decide))
  · exact binary_reduce (a:=a) (A:=max a 4) (R:=r) (le_max_left _ _)
      (Nat.mod_eq_of_lt hrB)
      (actual_binary_large (max a 4) (le_max_right _ _) r K hr (hr8.resolve_left ha))

/-- The recurring residue classes of binary partitions modulo a power of two. -/
theorem binary_recurring_iff (a r : ℕ) (hrB : r<2^(a+1)) :
    (∀ K : ℕ, ∃ n>K,Mary.b 2 (by decide) n%2^(a+1)=r) ↔
      (2∣r ∧ (a<2 ∨ r%8≠0)) := by
  constructor
  · intro h
    obtain ⟨n,hn,heq⟩ := h 1
    obtain ⟨h2,h8⟩ := BinaryPartition.actual_binary_exclusion n (by omega)
    have hd2 : 2∣2^(a+1) := by
      exact pow_dvd_pow 2 (by omega : 1≤a+1)
    have he2 := congrArg (·%2) heq
    rw [Nat.mod_mod_of_dvd _ hd2,h2] at he2
    refine ⟨Nat.dvd_of_mod_eq_zero he2.symm,?_⟩
    by_cases ha : a<2
    · exact Or.inl ha
    · right
      have hd8 : 8∣2^(a+1) := by
        change 2^3∣2^(a+1)
        exact pow_dvd_pow 2 (by omega)
      have he8 := congrArg (·%8) heq
      rw [Nat.mod_mod_of_dvd _ hd8] at he8
      exact fun hz => h8 (he8.trans hz)
  · rintro ⟨hr,hr8⟩ K
    exact actual_binary_all a r K hrB hr hr8

end EvenAry.Truncated.MixedSetup
