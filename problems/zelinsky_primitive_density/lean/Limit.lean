module

public import problems.zelinsky_primitive_density.lean.Primitive
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset Filter
open scoped Topology
namespace ZelinskyPrimitive

theorem upper_prime_eventual : ∃ J : ℕ, ∀ j≥J, (Nat.primesBelow (4*j+6)).card≤j := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨J,hJ⟩ := exists_nat_ge (max A (Real.exp (8*(Real.log 4+1))))
  refine ⟨J+2,?_⟩
  intro j hj
  let k := 4*j+5
  have hjr : (J:ℝ)≤j := by exact_mod_cast (show J≤j by omega)
  have hkJ : (J:ℝ)≤(k:ℝ) := by dsimp [k]; push_cast; linarith
  have hAk : A≤(k:ℝ) := (le_max_left _ _).trans (hJ.trans hkJ)
  have hlk : Real.exp (8*(Real.log 4+1))≤(k:ℝ) := (le_max_right _ _).trans (hJ.trans hkJ)
  have hlog : 8*(Real.log 4+1)≤Real.log (k:ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hlk
    simpa using this
  have hlogpos : 0<Real.log (k:ℝ) := by
    have hh := Real.log_nonneg (show (1:ℝ)≤4 by norm_num)
    linarith
  have hp := hA (k:ℝ) hAk
  rw [Nat.floor_natCast] at hp
  have hbound : (Nat.primeCounting k:ℝ) ≤ (k:ℝ)/8 := by
    apply hp.trans
    apply (div_le_iff₀ hlogpos).2
    have hkpos : 0≤(k:ℝ)/8 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog hkpos]
  have hk8 : (k:ℝ)/8≤(j:ℝ) := by
    have hj2 : (2:ℝ)≤j := by exact_mod_cast (show 2≤j by omega)
    dsimp [k]; push_cast; linarith
  change (Nat.primesLE k).card≤j
  rw [Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast hbound.trans hk8

private theorem pow16_bound (j : ℕ) (hj : 2≤j) : 8*j≤16^(j-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => norm_num
  | succ k ih =>
    have he : 2+(k+1)-1=(2+k-1)+1 := by omega
    rw [he,pow_succ]
    omega

theorem primitive_dyadic_upper (j N : ℕ) (hN : N<16^(j+1))
    (hπ : (Nat.primesBelow (4*j+6)).card≤j) :
    (primitiveFinset N).card ≤ 2^j * 4^(j+1) := by
  have hlog : Nat.log 2 N ≤ 4*j+4 := by
    have hh : N≤2^(4*j+4) := by
      have he : 16^(j+1)=(2^4)^(j+1) := by norm_num
      rw [he,←pow_mul] at hN
      have hEq : 4*(j+1)=4*j+4 := by omega
      rw [hEq] at hN
      exact hN.le
    have hh' := Nat.log_monotone (b:=2) hh
    simpa [Nat.log_pow (by decide : 1<2)] using hh'
  have hc : (Nat.primesBelow (Nat.log 2 N+2)).card ≤ j :=
    (card_le_card (Nat.primesBelow_mono (show Nat.log 2 N+2≤4*j+6 by omega))).trans hπ
  have hs : N.sqrt ≤ 4^(j+1) := by
    apply le_of_lt
    apply Nat.sqrt_lt'.2
    have he : (4^(j+1):ℕ)^2=16^(j+1) := by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num
    simpa only [he] using hN
  exact (primitive_count_bound N).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc) hs)

theorem tau_dyadic_lower (j N : ℕ) (hj : 2≤j) (hN : 16^j≤N) :
    (16:ℝ)^(j-1)/(8*(j:ℝ)) ≤ ((tauFinset N).card:ℝ) := by
  let X := 16^(j-1)
  have hX4 : 4≤X := by
    dsimp [X]
    exact (by decide : 4≤16^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hXN : 8*X≤N := by
    apply le_trans _ hN
    have he : (16:ℕ)^j=X*16 := by
      dsimp [X]
      rw [←pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    omega
  have hcount := tau_count_lower X N hXN
  rw [Nat.primesLE_card_eq_primeCounting] at hcount
  have hcount' : (Nat.primeCounting X:ℝ)≤((tauFinset N).card:ℝ)+1 := by exact_mod_cast hcount
  have hp := Chebyshev.pi_ge_of_four_le hX4
  have hlog : Real.log (X:ℝ) = 4*((j:ℝ)-1)*Real.log 2 := by
    dsimp [X]
    push_cast
    rw [Real.log_pow, show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    have he : (↑(j-1:ℕ):ℝ)=(j:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [he]
    ring
  have hjr : (2:ℝ)≤j := by exact_mod_cast hj
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hp' : (X:ℝ)/(4*(j:ℝ))≤(Nat.primeCounting X:ℝ) := by
    apply le_trans _ hp
    apply (le_div_iff₀ hl).2
    rw [hlog]
    have hpos : (0:ℝ)≤(X:ℝ)/(4*(j:ℝ)) := by positivity
    calc
      _ ≤ ((X:ℝ)/(4*(j:ℝ)))*(4*(j:ℝ)*Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        nlinarith
      _ = (X:ℝ)*Real.log 2 := by
        field_simp
  have hXbig : 8*(j:ℝ)≤(X:ℝ) := by exact_mod_cast pow16_bound j hj
  have hdenpos : 0 < 8*(j:ℝ) := by positivity
  have hXone : 1≤(X:ℝ)/(8*(j:ℝ)) := by
    apply (le_div_iff₀ hdenpos).2
    linarith
  have he : (X:ℝ)/(4*(j:ℝ))=2*((X:ℝ)/(8*(j:ℝ))) := by ring
  rw [he] at hp'
  change (16:ℝ)^(j-1)/(8*(j:ℝ)) ≤ _
  have heX : (X:ℝ)=(16:ℝ)^(j-1) := by push_cast [X]; rfl
  rw [← heX]
  linarith

end ZelinskyPrimitive

namespace ZelinskyPrimitive

private theorem sq_le_two_pow (j : ℕ) (hj : 4≤j) : j^2≤2^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 4+(k+1)=4+k+1 by omega, pow_succ 2 (4+k)]
    have hi := ih (by omega)
    nlinarith

theorem one_primitive_ratio_zero :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N,
    ((primitiveFinset n).card:ℝ)/((tauFinset n).card:ℝ)<ε := by
  intro ε hε
  obtain ⟨J,hJ⟩ := upper_prime_eventual
  obtain ⟨K,hK⟩ := exists_nat_ge (512/ε)
  let M := max J (K+5)
  refine ⟨16^M,?_⟩
  intro n hn
  let j := Nat.log 16 n
  have hn0 : n≠0 := by
    have hh : 0<16^M := by positivity
    omega
  have hMj : M≤j := Nat.le_log_of_pow_le (by decide) hn
  have hjJ : J≤j := (le_max_left _ _).trans hMj
  have hjK : K+5≤j := (le_max_right _ _).trans hMj
  have hj4 : 4≤j := by omega
  have hlo : 16^j≤n := Nat.pow_log_le_self _ hn0
  have hhi : n<16^(j+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hπ := hJ j hjJ
  have hupper := primitive_dyadic_upper j n hhi hπ
  have hlower := tau_dyadic_lower j n (by omega) hlo
  have hupper' : ((primitiveFinset n).card:ℝ)≤2^j*4^(j+1) := by exact_mod_cast hupper
  have hjpos : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hloPos : 0<(16:ℝ)^(j-1)/(8*(j:ℝ)) := by positivity
  have hTpos : 0<((tauFinset n).card:ℝ) := hloPos.trans_le hlower
  have hratio : ((primitiveFinset n).card:ℝ)/((tauFinset n).card:ℝ)≤512*(j:ℝ)/2^j := by
    calc
      _ ≤ (2^j*4^(j+1))/((tauFinset n).card:ℝ) := div_le_div_of_nonneg_right hupper' hTpos.le
      _ ≤ (2^j*4^(j+1))/((16:ℝ)^(j-1)/(8*(j:ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hloPos hlower
      _ = _ := by
        have h16 : (16:ℝ)^(j-1)*16 = (16:ℝ)^j := by
          rw [←pow_succ, Nat.sub_add_cancel (by omega)]
        have h16' : (16:ℝ)^j=(2:ℝ)^j*(2:ℝ)^j*(4:ℝ)^j := by rw [← mul_pow, ← mul_pow]; norm_num
        have he := h16.trans h16'
        rw [pow_succ]
        field_simp
        linear_combination (-32:ℝ)*he
  have hpow : (j:ℝ)^2≤(2:ℝ)^j := by exact_mod_cast sq_le_two_pow j hj4
  have hsmall : 512*(j:ℝ)/2^j≤512/(j:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hjpos).2
    nlinarith
  have hjK' : (K:ℝ)+5≤(j:ℝ) := by exact_mod_cast hjK
  have hlt : 512/(j:ℝ)<ε := by
    apply (div_lt_iff₀ hjpos).2
    have hh := (div_le_iff₀ hε).1 hK
    nlinarith
  exact hratio.trans_lt (hsmall.trans_lt hlt)

end ZelinskyPrimitive
