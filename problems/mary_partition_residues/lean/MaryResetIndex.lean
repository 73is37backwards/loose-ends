module


public import problems.mary_partition_residues.lean.MaryResetState

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

def nextIndex (m E t j : ℕ) : ℕ := m^resetLength E*(m*t+(j-1))
def resetIndex (m E t : ℕ) : ℕ := m^resetLength E*t

theorem next_mono {m E t j : ℕ} (hm : 3≤m) : t≤nextIndex m E t j := by
  have hp : 1≤m^resetLength E := by exact Nat.pow_pos (by omega)
  have h1 := Nat.mul_le_mul_right (m*t+(j-1)) hp
  have h2 := Nat.mul_le_mul_right t (show 1≤m by omega)
  unfold nextIndex
  omega

theorem next_grows {m E t : ℕ} (hm : 3≤m) : t<nextIndex m E t (m-1) := by
  have hp : 1≤m^resetLength E := by exact Nat.pow_pos (by omega)
  have h1 := Nat.mul_le_mul_right (m*t+(m-1-1)) hp
  have h2 := Nat.mul_le_mul_right t (show 1≤m by omega)
  unfold nextIndex
  omega

theorem reset_grows {m E t : ℕ} (hm : 3≤m) (hE : 1≤E) (ht : 0<t) :
    t<resetIndex m E t := by
  have hl : 1≤resetLength E := by
    unfold resetLength
    have h := Nat.mul_pos (show 0<E+1 by omega) (show 0<E by omega)
    omega
  have hp : m≤m^resetLength E := by
    calc
      m = m^1 := by simp
      _ ≤ m^resetLength E := Nat.pow_le_pow_right (by omega) hl
  have h1 := Nat.mul_le_mul_right t hp
  have h2 := Nat.mul_le_mul_right t (show 3≤m from hm)
  unfold resetIndex
  omega

theorem actual_valid_initial {m E d : ℕ} (hm : 2≤m) :
    Near (E+1) d (EvenAry.PolyPrefix (Mary.block m hm) 0) := by
  exact ⟨0,0,by simp [EvenAry.PolyPrefix]⟩


theorem tri_minus_two {m p : ℕ} (hm : 3≤m) (hp : Odd p) (hpm : p∣m) :
    EvenAry.tri (m-2) ≡ 1 [MOD p] := by
  have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
  have he : 2*EvenAry.tri (m-2)+3*m=m*m+2 := by
    rw [Mary.two_tri]
    have h1 : m=(m-2)+2 := by omega
    calc
      (m-2)*(m-2+1)+3*m = (m-2)*(m-2+1)+3*((m-2)+2) := by rw [← h1]
      _ = ((m-2)+2)*((m-2)+2)+2 := by ring
      _ = m*m+2 := by rw [← h1]
  have hh : 2*EvenAry.tri (m-2) ≡ 2 [MOD p] := by
    have hh1 : 3*m ≡ 0 [MOD p] := by simpa using hm0.mul_left 3
    have hh2 : m*m+2 ≡ 2 [MOD p] := by simpa using (hm0.mul hm0).add (Nat.ModEq.refl 2)
    rw [← he] at hh2
    exact Nat.ModEq.add_right_cancel hh1 (by simpa using hh2)
  exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hp) (by simpa using hh)

theorem effective_minus_one {m p E : ℕ} (hm : 3≤m) (hp : Odd p) (hpm : p∣m)
    (hE : 1≤E) :
    Mary.effective m (by omega) (resetLength E) (m-1) ≡ 2*m-1 [MOD m*p] := by
  have hL : 1≤resetLength E := by unfold resetLength; exact Nat.mul_pos (by omega) (by omega)
  have he := Mary.effective_mod_prime m (by omega) p hp hpm
    (resetLength E) (m-1) hL ⟨by omega,by omega⟩
  rw [show m-1-1=m-2 by omega] at he
  have ht := (tri_minus_two hm hp hpm).mul_left' m
  have hh : m-1+m*EvenAry.tri (m-2) ≡ m-1+m [MOD m*p] := by
    simpa using (Nat.ModEq.refl (m-1)).add ht
  exact he.trans (by rwa [show m-1+m=2*m-1 by omega] at hh)

end
end MaryReset
