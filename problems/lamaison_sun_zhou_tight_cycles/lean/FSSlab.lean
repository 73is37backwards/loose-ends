module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle

theorem fsSlab_exists (k : ℕ) (hk : 2^(120*512)≤k) :
    ∃ b,fsSlab b k := by
  have hk0 : k≠0 := by
    intro he
    rw [he] at hk
    exact (not_le_of_gt (pow_pos (by decide : 0<(2:ℕ)) _)) hk
  let b := k.log2/120
  refine ⟨b,?_,?_,?_⟩
  · have H := (Nat.le_log2 hk0).mpr hk
    exact (Nat.le_div_iff_mul_le (by decide : 0<120)).mpr (by omega)
  · exact (Nat.le_log2 hk0).mp (Nat.mul_div_le k.log2 120)
  · exact (Nat.log2_lt hk0).mp (Nat.lt_mul_div_succ k.log2 (by decide : 0<120))

end LSZTightCycles.GeneralCycle
