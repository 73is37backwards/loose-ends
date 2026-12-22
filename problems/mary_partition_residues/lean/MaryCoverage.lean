module

public import problems.mary_partition_residues.lean.MaryResetComplete
public import problems.mary_partition_residues.lean.MaryResetAllComplete

@[expose] public section

namespace Mary

/-- Full residue coverage at prime-supported moduli for the literal partition
count whenever the extension is odd or the base is divisible by four. -/
theorem supported_residue_coverage {m D : ℕ} (hm : 3≤m) (hD : 0<D)
    (H : SmoothOdd.Supported m D) (hAllowed : Odd D ∨ 4∣m)
    {r : ℕ} (hr : r<m*D) (N : ℕ) :
    ∃ n>N, b m (by omega) n%(m*D)=r := by
  rcases hAllowed with hodd | h4
  · exact MaryReset.actual_odd_smooth hm hodd H hr N
  · have hm4 : 4≤m := Nat.le_of_dvd (by omega) h4
    exact MaryReset.actual_all_smooth hm4 h4 hD H hr N

end Mary
