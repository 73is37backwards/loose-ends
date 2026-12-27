module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace BalancedBeta

/-- The actual width scales at most linearly above the exact base row k₀. -/
theorem width_scales {k k₀ r a D : ℕ} (hk : k₀≤k) (_hk₀ : 0<k₀)
    (ha : a*(a+1)≤4*r*k) (hD : 1≤D) (hDsq : 4*r*k₀≤(D-1)^2) :
    (k+a+1)*k₀≤(k₀+D)*k := by
  have ha2 : a^2≤4*r*k := by
    have H : a*a≤a*(a+1) := Nat.mul_le_mul_left _ (by omega)
    simpa [pow_two] using H.trans ha
  have hscale : (a*k₀)^2≤((D-1)*k)^2 := calc
    _ = a^2*k₀^2 := by rw [mul_pow]
    _ ≤ (4*r*k)*k₀^2 := Nat.mul_le_mul_right _ ha2
    _ = (4*r*k₀)*(k*k₀) := by ring
    _ ≤ (D-1)^2*(k*k) := Nat.mul_le_mul hDsq (Nat.mul_le_mul_left _ hk)
    _ = ((D-1)*k)^2 := by rw [mul_pow,pow_two k]
  have hale : a*k₀≤(D-1)*k := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hscale
  have hd : D-1+1=D := by omega
  calc
    _ = k*k₀+a*k₀+k₀ := by ring
    _ ≤ k*k₀+(D-1)*k+k := by omega
    _ = (k₀+(D-1)+1)*k := by ring
    _ = _ := by rw [Nat.add_assoc,hd]

/-- Exact rational mass comparison at k₀ propagates upward using only integers.
The paired spectral factor lower bound is the sole premise involving F. -/
theorem integer_mass_growth {k k₀ r a D n den F : ℕ}
    (hk : k₀≤k) (hk₀ : 0<k₀) (hkr : 4*r≤k₀+1) (hr : 0<r)
    (ha : a*(a+1)≤4*r*k) (hD : 1≤D) (hDsq : 4*r*k₀≤(D-1)^2)
    (_hden : 0<den) (hn : n≤(2*r+1)*den)
    (hbase : (k₀^(r+1)*(k₀+1-4*r)^r)^den>
      (r.factorial*(r+1).factorial)^den*(k₀+D)^n)
    (hF : k^(r+1)*(k+1-4*r)^r≤r.factorial*(r+1).factorial*F) :
    (k+a+1)^n < F^den := by
  let B := r.factorial*(r+1).factorial
  let A := k₀^(r+1)*(k₀+1-4*r)^r
  let L := (2*r+1)*den
  have hB : 0<B := by dsimp [B]; positivity
  have hkr' : 4*r≤k+1 := by omega
  have hleft : (k₀+1-4*r)*k≤(k+1-4*r)*k₀ := by
    have hc : 4*r-1+1=4*r := by omega
    have he₀ : k₀+1-4*r+(4*r-1)=k₀ := by omega
    have he : k+1-4*r+(4*r-1)=k := by omega
    have hmul := Nat.mul_le_mul_left (4*r-1) hk
    calc
      _ = k₀*k-(4*r-1)*k := by rw [←Nat.sub_mul]; congr 1; omega
      _ ≤ k*k₀-(4*r-1)*k₀ := by rw [mul_comm k₀ k]; exact Nat.sub_le_sub_left hmul _
      _ = _ := by rw [←Nat.sub_mul]; congr 1; omega
  have hmain : k^(2*r+1)*A≤(B*F)*k₀^(2*r+1) := by
    calc
      _ = k^(r+1)*k₀^(r+1)*((k₀+1-4*r)*k)^r := by
        dsimp [A]; rw [mul_pow]; rw [show 2*r+1=r+1+r by omega,pow_add]; ring
      _ ≤ k^(r+1)*k₀^(r+1)*((k+1-4*r)*k₀)^r :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleft _)
      _ = (k^(r+1)*(k+1-4*r)^r)*k₀^(2*r+1) := by
        rw [mul_pow,show 2*r+1=r+1+r by omega,pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hF
  have hmainPow : k^L*A^den≤(B^den*F^den)*k₀^L := by
    calc
      _ = (k^(2*r+1)*A)^den := by simp only [mul_pow,←pow_mul,L]
      _ ≤ ((B*F)*k₀^(2*r+1))^den := Nat.pow_le_pow_left hmain den
      _ = _ := by simp only [mul_pow,←pow_mul,L]
  have hbound : B^den*(k^L*(k₀+D)^n)<B^den*(F^den*k₀^L) := calc
    _ = k^L*(B^den*(k₀+D)^n) := by ring
    _ < k^L*A^den := Nat.mul_lt_mul_of_pos_left hbase (pow_pos (hk₀.trans_le hk) _)
    _ ≤ (B^den*F^den)*k₀^L := hmainPow
    _ = _ := by ring
  have hbound' : k^L*(k₀+D)^n < F^den*k₀^L := Nat.lt_of_mul_lt_mul_left hbound
  have hDmul : (k+a+1)*k₀≤(k₀+D)*k := width_scales hk hk₀ ha hD hDsq
  have hM : (k+a+1)^n*k₀^L≤k^L*(k₀+D)^n := calc
    _ = ((k+a+1)*k₀)^n*k₀^(L-n) := by
      rw [mul_pow, mul_assoc,←pow_add,Nat.add_sub_cancel' hn]
    _ ≤ ((k₀+D)*k)^n*k^(L-n) := Nat.mul_le_mul (Nat.pow_le_pow_left hDmul _) (Nat.pow_le_pow_left hk _)
    _ = _ := by rw [mul_pow]; rw [mul_assoc,←pow_add,Nat.add_sub_cancel' hn]; ring
  exact Nat.lt_of_mul_lt_mul_right (hM.trans_lt hbound')

/-- Turn the strict integer power comparison and logarithmic upper bound into a contradiction. -/
theorem mass_growth_contradiction {F M n den : ℕ} {S : ℝ}
    (_hF : 0<F) (hM : 1<M) (hd : 0<den) (hg : M^n<F^den)
    (hlog : Real.log (F:ℝ) ≤ S*Real.log (M:ℝ))
    (hS : S≤(n:ℝ)/(den:ℝ)) : False := by
  have hpow : (M:ℝ)^n<(F:ℝ)^den := by exact_mod_cast hg
  have hMpos : 0<(M:ℝ) := by positivity
  have hp := Real.log_lt_log (by positivity : 0<(M:ℝ)^n) hpow
  rw [Real.log_pow,Real.log_pow] at hp
  have hden : 0<(den:ℝ) := by exact_mod_cast hd
  have hMlog : 0<Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM)
  have HH := mul_le_mul_of_nonneg_left hlog hden.le
  have HS := (le_div_iff₀ hden).mp hS
  have H := mul_le_mul_of_nonneg_right HS hMlog.le
  nlinarith only [hp,HH,H]

end BalancedBeta
