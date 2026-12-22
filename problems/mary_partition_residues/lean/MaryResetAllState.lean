module


public import problems.mary_partition_residues.lean.MaryResetPairs

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

theorem half_pow_to_base {m D E : ℕ} (h4 : 4∣m) (hD : D∣(m/2)^E) : D∣m^E := by
  have h2 : 2∣m := dvd_trans (by decide : 2∣4) h4
  have hh : m/2∣m := by
    obtain ⟨a,ha⟩ := h2
    rw [ha,show 2*a/2=a by omega]
    exact dvd_mul_left _ _
  exact hD.trans (pow_dvd_pow_of_dvd hh _)

def macroIndex (m E t : ℕ) : ℕ := m^resetLength E*pairIndex m t (m-1) (m-1)
def macroScalar (m : ℕ) (hm : 2≤m) (E : ℕ) : ℕ := Mary.block m hm (macroIndex m E 0)
def pairScalar (m : ℕ) (hm : 2≤m) (j : ℕ) : ℕ :=
  Mary.block m hm (pairIndex m 0 (m-1) (m-j))

theorem state_macro {m D E d : ℕ} (hm : 4≤m) (h4 : 4∣m) (hDpos : 0<D)
    (hD : D∣(m/2)^E) (hE : 1≤E) (hdD : d∣D) {t : ℕ}
    (h : Near (E+1) d (EvenAry.PolyPrefix (Mary.block m (by omega)) t)) :
    Near (E+1) d (EvenAry.PolyPrefix (Mary.block m (by omega)) (macroIndex m E t)) ∧
    Mary.block m (by omega) (macroIndex m E t) ≡
      macroScalar m (by omega) E*Mary.block m (by omega) t [MOD m*d] := by
  constructor
  · exact state_reset_even hm h4 hDpos hD hE hdD (pairIndex m t (m-1) (m-1))
  · exact pair_and_zeros (by omega) (Mary.block_zero m (by omega))
      (Mary.block_succ m (by omega)) (divisor_power (half_pow_to_base h4 hD) hdD)
      h (m-1) (m-1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (resetLength E)

theorem state_final_pair {m D E d : ℕ} (hm : 4≤m) (h4 : 4∣m)
    (hD : D∣(m/2)^E) (hdD : d∣D) {t : ℕ}
    (h : Near (E+1) d (EvenAry.PolyPrefix (Mary.block m (by omega)) t))
    (j : ℕ) (hj : 1≤j ∧ j<m) :
    Mary.block m (by omega) (pairIndex m t (m-1) (m-j)) ≡
      pairScalar m (by omega) j*Mary.block m (by omega) t [MOD m*d] := by
  exact final_pair (by omega) (Mary.block_zero m (by omega)) (Mary.block_succ m (by omega))
    (divisor_power (half_pow_to_base h4 hD) hdD) h (m-1) (m-j)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem state_final_single {m d E : ℕ} (hm : 2≤m) {t : ℕ}
    (h : Near (E+1) d (EvenAry.PolyPrefix (Mary.block m hm) t))
    (j : ℕ) (hj : 1≤j∧j≤m) :
    Mary.block m hm (m*t+(j-1)) ≡ j*Mary.block m hm t [MOD m*d] :=
  final_single hm (Mary.block_succ m hm) h j hj

theorem final_single_mono {m t j : ℕ} (hm : 2≤m) : t≤m*t+(j-1) := by
  have := Nat.mul_le_mul_right t (show 1≤m by omega)
  omega

end
end MaryReset
