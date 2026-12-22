module


public import problems.mary_partition_residues.lean.MaryResetEven

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

/-- Two successive digits, using the index digits j−1 and k−1. -/
def pairIndex (m t j k : ℕ) : ℕ := m*(m*t+(j-1))+(k-1)

theorem scaled_value {m d K : ℕ} {B : ℕ → ℕ} {t u a : ℕ}
    (h : Scaled K d m B t u (a:ℤ)) :
    B t ≡ a*B u [MOD m*d] := by
  have hdiv : ((m*d:ℕ):ℤ) ∣ (B t:ℤ)-((a*B u:ℕ):ℤ) := by
    simpa using h.1
  exact Int.natCast_modEq_iff.mp
    (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdiv))

theorem final_single {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    {t : ℕ} (h : Near (K+1) d (EvenAry.PolyPrefix B t))
    (j : ℕ) (hj : 1≤j ∧ j≤m) :
    B (m*t+(j-1)) ≡ j*B t [MOD m*d] := by
  rw [EvenAry.digit hm hstep t (j-1) (by omega),show j-1+1=j by omega]
  have hdiv : (d:ℤ)∣(EvenAry.Prefix B t:ℤ) := by
    simpa [EvenAry.polyPrefix_coeff_zero] using
      near_coeff h (by omega : 0<K+1)
  have hdvd : d∣EvenAry.Prefix B t := by exact_mod_cast hdiv
  have hz : m*EvenAry.Prefix B t ≡ 0 [MOD m*d] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left m hdvd)
  simpa using hz.add (Nat.ModEq.refl (j*B t))

theorem final_pair {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (h0 : B 0=1) (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t : ℕ}
    (h : Near (K+1) d (EvenAry.PolyPrefix B t))
    (j k : ℕ) (hj : 1≤j ∧ j≤m) (hk : 1≤k ∧ k≤m) :
    B (pairIndex m t j k) ≡ B (pairIndex m 0 j k)*B t [MOD m*d] := by
  have h1 := scaled_digit hm hstep hd (scaled_initial (m:=m) h0 h) (j-1) (by omega)
  have h2 := scaled_digit hm hstep hd h1 (k-1) (by omega)
  have hh := scaled_value h2
  simpa [pairIndex,Nat.mul_comm] using hh

theorem pair_and_zeros {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (h0 : B 0=1) (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t : ℕ}
    (h : Near (K+1) d (EvenAry.PolyPrefix B t))
    (j k : ℕ) (hj : 1≤j ∧ j≤m) (hk : 1≤k ∧ k≤m) (L : ℕ) :
    B (m^L*pairIndex m t j k) ≡ B (m^L*pairIndex m 0 j k)*B t [MOD m*d] := by
  have h1 := scaled_digit hm hstep hd (scaled_initial (m:=m) h0 h) (j-1) (by omega)
  have h2 := scaled_digit hm hstep hd h1 (k-1) (by omega)
  have h3 := scaled_zeros hm hstep hd h2 L
  have hh := scaled_value h3
  simpa [pairIndex,Nat.mul_comm] using hh

theorem pair_mono {m t j k : ℕ} (hm : 2≤m) :
    t≤pairIndex m t j k := by
  have h1 := Nat.mul_le_mul_right t (show 1≤m by omega)
  have h2 := Nat.mul_le_mul_right (m*t+(j-1)) (show 1≤m by omega)
  unfold pairIndex
  omega

theorem pair_grows {m t : ℕ} (hm : 3≤m) :
    t<pairIndex m t (m-1) (m-1) := by
  have h1 := Nat.mul_le_mul_right t (show 1≤m by omega)
  have h2 := Nat.mul_le_mul_right (m*t+(m-1-1)) (show 1≤m by omega)
  unfold pairIndex
  omega

theorem macro_grows {m E t : ℕ} (hm : 3≤m) :
    t<m^resetLength E*pairIndex m t (m-1) (m-1) := by
  have h := pair_grows (t:=t) hm
  have hp : 1≤m^resetLength E := by exact Nat.pow_pos (by omega)
  have h' := Nat.mul_le_mul_right (pairIndex m t (m-1) (m-1)) hp
  omega

end
end MaryReset
