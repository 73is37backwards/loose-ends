module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


namespace Clique610.Arithmetic

/-- The constant in the finite occupancy estimate. -/
def localC (t L : ℕ) : ℕ := 2 * (((2*t+1)^2 * (1+6*(1+2*t*(L+1)))) ^ (2*t))

theorem base_bound (t L k : ℕ) (hL : 1 ≤ L) (ht : t ≤ L)
    (hk : L ≤ 2^(k+1)) :
    (2*t+1)^2 * (1+6*(1+2*t*(L+1))) ≤ 2^(4*k+13) := by
  have hD : 2*t+1 ≤ 3*L := by omega
  have hD2 : (2*t+1)^2 ≤ (3*L)^2 := Nat.pow_le_pow_left hD _
  have hM : 1+6*(1+2*t*(L+1)) ≤ 31*L^2 := by
    have hmul := Nat.mul_le_mul_right (L+1) ht
    have hsq : L ≤ L^2 := by nlinarith
    nlinarith
  calc
    _ ≤ (3*L)^2 * (31*L^2) := Nat.mul_le_mul hD2 hM
    _ = 279*L^4 := by ring
    _ ≤ 512 * (2^(k+1))^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk _)
    _ = 2^(4*k+13) := by rw [← pow_mul]; rw [show (512 : ℕ) = 2^9 by decide, ← pow_add]; congr 1; omega

theorem constant_bound (t L k : ℕ) (hL : 1 ≤ L) (ht : t ≤ L)
    (hk : L ≤ 2^(k+1)) : t*localC t L ≤ 2^(k+2 + 2*t*(4*k+13)) := by
  have ht2 := ht.trans hk
  unfold localC
  calc
    _ ≤ 2^(k+1) * (2 * (2^(4*k+13))^(2*t)) :=
      Nat.mul_le_mul ht2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_bound t L k hL ht hk) _))
    _ = 2^(k+2 + 2*t*(4*k+13)) := by rw [← pow_mul, ← pow_succ']; rw [← pow_add]; congr 1; ring

lemma large_pow_aux (k : ℕ) (hk : 10 ≤ k) : 32*(k+2) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma log_bound_aux (H : ℕ) (hH : 1024 ≤ H) :
    16*(Nat.log 2 (H+1)+2) ≤ H := by
  set k := Nat.log 2 (H+1)
  have hk : 10 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hpow : 2^k ≤ H+1 := Nat.pow_log_le_self _ (by omega)
  have hsmall := large_pow_aux k hk
  omega

lemma self_le_pow_half (H : ℕ) (hH : 6 ≤ H) : H ≤ 2^(H/2) := by
  induction H, hH using Nat.le_induction with
  | base => decide
  | succ H hH ih =>
    by_cases h : H%2=0
    · have hq : (H+1)/2 = H/2 := by omega
      rw [hq]
      -- For even H≥6, use the elementary estimate on 2^k.
      have hK : 3 ≤ H/2 := by omega
      have aux : ∀ k ≥ 3, 2*k+1 ≤ 2^k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [pow_succ]; omega
      have hle := aux (H/2) hK
      omega
    · have hq : (H+1)/2 = H/2+1 := by omega
      rw [hq,pow_succ]
      omega

/-- An explicit degree-uniform logarithmic parameter. -/
def parameter (n : ℕ) : ℕ :=
  Nat.log 2 n / (512*(Nat.log 2 (Nat.log 2 n+1)+1))

lemma parameter_le_log (n : ℕ) : parameter n ≤ Nat.log 2 n := Nat.div_le_self _ _

lemma parameter_ge_one (n : ℕ) (hH : 2^16 ≤ Nat.log 2 n) : 1 ≤ parameter n := by
  unfold parameter
  apply (Nat.le_div_iff_mul_le (by omega)).2
  simp only [one_mul]
  set H := Nat.log 2 n
  set k := Nat.log 2 (H+1)
  have hk : 16 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hpow : 2^k ≤ H+1 := Nat.pow_log_le_self _ (by omega)
  have aux : ∀ k ≥ 16, 512*(k+1)+1 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have hle := aux k hk
  omega

/-- In the large-degree range, the finite occupancy estimate applies. -/
theorem degree_condition (n d : ℕ) (hH : 2^16 ≤ Nat.log 2 n)
    (hdn : d ≤ n) (hd : 2^(Nat.log 2 n/4) ≤ d) :
    parameter n * localC (parameter n) (Nat.clog 2 d) ≤ d := by
  set H := Nat.log 2 n
  set k := Nat.log 2 (H+1)
  set t := parameter n
  set L := Nat.clog 2 d
  have hL : 1 ≤ L := by
    apply Nat.clog_pos (by decide)
    have hp : 2^1 ≤ 2^(H/4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hLn : L ≤ H+1 := by
    apply Nat.clog_le_of_le_pow
    exact hdn.trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) n))
  have hLK : L ≤ 2^(k+1) := hLn.trans (le_of_lt (Nat.lt_pow_succ_log_self (by decide) (H+1)))
  have htdef : t = H/(512*(k+1)) := rfl
  have htprod : t*(512*(k+1)) ≤ H := by rw [htdef]; exact Nat.div_mul_le_self _ _
  have htH : 512*t ≤ H := by nlinarith
  have ht : t ≤ L := by
    have hpow : d ≤ 2^L := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) d
    have hHL : H/4 ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hd.trans hpow)
    omega
  have hsmall : 16*(k+2) ≤ H := log_bound_aux H (by omega)
  have hexp : 16*(2*t*(4*k+13)) ≤ H := by nlinarith
  have he : k+2+2*t*(4*k+13) ≤ H/4 := by omega
  exact (constant_bound t L k hL ht hLK).trans ((Nat.pow_le_pow_right (by decide) he).trans hd)

/-- The arithmetic consequence of the finite occupancy estimate and two elementary bounds. -/
theorem squared_bound (n d b : ℕ) (hH : 2^16 ≤ Nat.log 2 n)
    (hdn : d ≤ n) (hbd : d ≤ b) (hgreedy : n ≤ (d+1)*b)
    (hlocal : ∀ t L : ℕ, 1 ≤ t → 1 ≤ L →
      t*localC t L ≤ d → d ≤ 2^L → n*t ≤ 4*d*b) :
    n*parameter n ≤ 4*b^2 := by
  set H := Nat.log 2 n
  set t := parameter n
  by_cases hd : 2^(H/4) ≤ d
  · have hL : 1 ≤ Nat.clog 2 d := by
      apply Nat.clog_pos (by decide)
      have hp : 2^1 ≤ 2^(H/4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (hlocal t (Nat.clog 2 d) (parameter_ge_one n hH) hL
      (degree_condition n d hH hdn hd) (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) d)).trans (by nlinarith)
  · have hpowd : d+1 ≤ 2^(H/4) := by omega
    have htn : t ≤ H := parameter_le_log n
    have hHpow : H ≤ 2^(H/2) := self_le_pow_half H (by omega)
    have hexp : 2*(H/4)+H/2 ≤ H := by omega
    have hn0 : n ≠ 0 := by intro h; subst n; simp [H] at hH
    have hpow : (d+1)^2*t ≤ n := calc
      _ ≤ (2^(H/4))^2 * 2^(H/2) := Nat.mul_le_mul (Nat.pow_le_pow_left hpowd _) (htn.trans hHpow)
      _ = 2^(2*(H/4)+H/2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2^H := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ n := Nat.pow_log_le_self _ hn0
    have hsq := Nat.pow_le_pow_left hgreedy 2
    have hmul := Nat.mul_le_mul_right t hsq
    have hmul2 := Nat.mul_le_mul_right (b^2) hpow
    have hcancel : n*(n*t) ≤ n*b^2 := by
      calc
        _ = n^2*t := by ring
        _ ≤ ((d+1)*b)^2*t := hmul
        _ = ((d+1)^2*t)*b^2 := by ring
        _ ≤ _ := hmul2
    have hle : n*t ≤ b^2 := Nat.le_of_mul_le_mul_left hcancel (Nat.pos_of_ne_zero hn0)
    omega

lemma log_two_bounds : 1/2 ≤ Real.log (2:ℝ) ∧ Real.log (2:ℝ) ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

/-- The dyadic parameter is a uniform multiple of log n / log log n. -/
theorem parameter_real_comparison (n : ℕ) (hH : 2^16 ≤ Nat.log 2 n) :
    1 ≤ Real.log (Real.log (n:ℝ)) ∧
      Real.log (n:ℝ) ≤ 14336 * (parameter n : ℝ) * Real.log (Real.log (n:ℝ)) := by
  set H := Nat.log 2 n
  set k := Nat.log 2 (H+1)
  set t := parameter n
  have hn0 : n ≠ 0 := by intro h; subst n; simp [H] at hH
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hpow1 : (2:ℝ)^H ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hpow2 : (n:ℝ) ≤ (2:ℝ)^(H+1) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n)
  have hlog1 := Real.log_le_log (by positivity : 0 < (2:ℝ)^H) hpow1
  have hlog2 := Real.log_le_log hnpos hpow2
  rw [Real.log_pow] at hlog1 hlog2
  push_cast at hlog2
  have hloglo : (H:ℝ)/2 ≤ Real.log (n:ℝ) := by
    have hl := log_two_bounds.1
    have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (H:ℝ))
    linarith
  have hHreal : (65536:ℝ) ≤ (H:ℝ) := by exact_mod_cast hH
  have hloghi : Real.log (n:ℝ) ≤ 2*(H:ℝ) := by
    have hu := log_two_bounds.2
    have hmul := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (H:ℝ)+1)
    linarith
  have hlogn : 4 ≤ Real.log (n:ℝ) := by linarith
  have hloglog : 1 ≤ Real.log (Real.log (n:ℝ)) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hlogn
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow] at h
    norm_num at h
    have hl := log_two_bounds.1
    linarith
  have hkpow : (2:ℝ)^k ≤ (H:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : H+1≠0)
  have hklog := Real.log_le_log (by positivity : 0 < (2:ℝ)^k) hkpow
  rw [Real.log_pow] at hklog
  have hklog2 : (k:ℝ)/2 ≤ Real.log ((H:ℝ)+1) := by
    have hmul := mul_le_mul_of_nonneg_left log_two_bounds.1 (by positivity : 0 ≤ (k:ℝ))
    linarith
  have hHplus : (H:ℝ)+1 ≤ 4*Real.log (n:ℝ) := by linarith
  have hhin := Real.log_le_log (by positivity : 0 < (H:ℝ)+1) hHplus
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (by linarith : Real.log (n:ℝ) ≠ 0),
    show (4:ℝ)=2^2 by norm_num, Real.log_pow] at hhin
  norm_num at hhin
  have hkbound : (k:ℝ)+1 ≤ 7 * Real.log (Real.log (n:ℝ)) := by
    have hu := log_two_bounds.2
    linarith
  have htdef : t = H/(512*(k+1)) := rfl
  have hdpos : 0 < 512*(k+1) := by omega
  have hmod := Nat.mod_lt H hdpos
  have hdiv := Nat.mod_add_div H (512*(k+1))
  have hHlt : H ≤ (t+1)*(512*(k+1)) := by
    rw [htdef]
    nlinarith
  have ht1 : 1 ≤ t := parameter_ge_one n hH
  have hfloor : H ≤ 1024*t*(k+1) := by
    have hmul := Nat.mul_le_mul_right (512*(k+1)) (show t+1≤2*t by omega)
    nlinarith
  have hfloorR : (H:ℝ) ≤ 1024*(t:ℝ)*((k:ℝ)+1) := by exact_mod_cast hfloor
  have hmul := mul_le_mul_of_nonneg_left hkbound (by positivity : 0 ≤ (t:ℝ))
  constructor
  · exact hloglog
  · nlinarith

/-- Explicit numerical asymptotic bound, with only the graph-specific finite estimate as input. -/
theorem sqrt_log_bound (n d b : ℕ) (hH : 2^16 ≤ Nat.log 2 n)
    (hdn : d ≤ n) (hbd : d ≤ b) (hgreedy : n ≤ (d+1)*b)
    (hlocal : ∀ t L : ℕ, 1 ≤ t → 1 ≤ L →
      t*localC t L ≤ d → d ≤ 2^L → n*t ≤ 4*d*b) :
    (1/256 : ℝ) * Real.sqrt ((n:ℝ)*Real.log (n:ℝ)/Real.log (Real.log (n:ℝ))) ≤ (b:ℝ) := by
  have hs : (n:ℝ)*(parameter n:ℝ) ≤ 4*(b:ℝ)^2 := by
    exact_mod_cast squared_bound n d b hH hdn hbd hgreedy hlocal
  obtain ⟨hl, hp⟩ := parameter_real_comparison n hH
  have hll : 0 < Real.log (Real.log (n:ℝ)) := by linarith
  have hdiv : Real.log (n:ℝ) / Real.log (Real.log (n:ℝ)) ≤ 14336*(parameter n:ℝ) :=
    (div_le_iff₀ hll).2 hp
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (n:ℝ))
  have hin : (n:ℝ)*Real.log (n:ℝ)/Real.log (Real.log (n:ℝ)) ≤ (256*(b:ℝ))^2 := by
    rw [mul_div_assoc]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hin
  rw [Real.sqrt_sq (by positivity : 0 ≤ 256*(b:ℝ))] at hsqrt
  linarith

#print axioms degree_condition
#print axioms squared_bound
#print axioms parameter_real_comparison
#print axioms sqrt_log_bound
end Clique610.Arithmetic

namespace Clique610.Arithmetic

lemma pow_ge_square (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h : (k+1)^2≤2*k^2 := by nlinarith
    exact h.trans (by omega)

/-- The arithmetic parameter grows without bound, uniformly in the vertex count. -/
theorem parameter_eventually_ge (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    2^16 ≤ Nat.log 2 n ∧ m ≤ parameter n := by
  let K := 1024*(m+1)
  use 2^(2^K)
  intro n hn
  set H := Nat.log 2 n
  set k := Nat.log 2 (H+1)
  have hH : 2^K ≤ H := Nat.le_log_of_pow_le (by decide) hn
  have hK : 16 ≤ K := by dsimp [K]; omega
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk4 : 4 ≤ k := by omega
  have hpow : 2^k ≤ H+1 := Nat.pow_log_le_self _ (by omega)
  have hs : k^2 ≤ 2^k := pow_ge_square k hk4
  have hb : 512*m*(k+1)+1≤k^2 := by
    have hkm : 1024*(m+1) ≤ k := hk
    have hh := Nat.mul_le_mul_right (k+1) hkm
    nlinarith
  constructor
  · exact (Nat.pow_le_pow_right (by decide) hK).trans hH
  · unfold parameter
    apply (Nat.le_div_iff_mul_le (by omega)).2
    change m*(512*(k+1))≤H
    nlinarith

/-- The first Erdős question in its uniform eventual form follows using only
    the two elementary graph bounds and the finite parameter estimate. -/
theorem ratio_eventually_ge (K : ℕ) : ∃ N : ℕ,
    ∀ n d b : ℕ, N ≤ n → d ≤ n → d ≤ b → n ≤ (d+1)*b →
    (∀ t L : ℕ, 1 ≤ t → 1 ≤ L →
      t*localC t L ≤ d → d ≤ 2^L → n*t ≤ 4*d*b) →
    (K:ℝ)*Real.sqrt n ≤ (b:ℝ) := by
  obtain ⟨N,hN⟩:= parameter_eventually_ge (4*K^2)
  use N
  intro n d b hn hdn hbd hgreedy hlocal
  have ⟨hH,ht⟩ := hN n hn
  have hsq := squared_bound n d b hH hdn hbd hgreedy hlocal
  have h : n*(4*K^2) ≤ 4*b^2 := (Nat.mul_le_mul_left n ht).trans hsq
  have h : K^2*n ≤ b^2 := by nlinarith
  have hr : (K:ℝ)^2*(n:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast h
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_mul (by positivity : 0 ≤ (K:ℝ)^2),Real.sqrt_sq (Nat.cast_nonneg K),Real.sqrt_sq (Nat.cast_nonneg b)] at hs
  exact hs

#print axioms ratio_eventually_ge
end Clique610.Arithmetic
