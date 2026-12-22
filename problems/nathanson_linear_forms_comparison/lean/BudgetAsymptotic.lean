module

public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

open Filter Finset
open scoped Topology
namespace NathansonComparison
noncomputable section

/-- Two nested integer roots give a clean polynomial sample-size estimate. -/
theorem nested_root_bound {h p : ℕ} (hh : 3≤h) (hp : 0<p) :
    let m := Nat.nthRoot h p
    let t := Nat.nthRoot (32*h*h) p
    1≤m ∧ 1≤t ∧ m^h≤p ∧ t^(32*h)≤m := by
  let m := Nat.nthRoot h p
  let t := Nat.nthRoot (32*h*h) p
  have hm : 1≤m := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using (show 1≤p by omega))
  have hD : 0<32*h*h := by positivity
  have ht : 1≤t := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using (show 1≤p by omega))
  have hmP : m^h≤p := Nat.pow_nthRoot_le (.inl (by omega))
  have htP : t^(32*h*h)≤p := Nat.pow_nthRoot_le (.inl (by omega))
  refine ⟨hm,ht,hmP,(Nat.le_nthRoot_iff (by omega)).2 ?_⟩
  rw [←pow_mul]
  exact htP

/-- Upper bound on any one repeated-input bad pattern. -/
theorem repeat_root_bound {h p v : ℕ} (hh : 3≤h) (hp : 0<p)
    (hv : v<h) (hv0 : 0<v) :
    let m := Nat.nthRoot h p
    let t := Nat.nthRoot (32*h*h) p
    (p:ℝ)^(v-1)*((t:ℝ)*((m:ℝ)/p))^v ≤ 1/(t:ℝ) := by
  let m := Nat.nthRoot h p
  let t := Nat.nthRoot (32*h*h) p
  have ⟨hm,ht,hmP,htm⟩ := nested_root_bound hh hp
  change (p:ℝ)^(v-1)*((t:ℝ)*((m:ℝ)/p))^v ≤ 1/(t:ℝ)
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hnum : (t*m)^v*t ≤ p := by
    rw [mul_pow,mul_assoc,mul_comm (m^v) t,←mul_assoc,←pow_succ]
    calc
      t^(v+1)*m^v ≤ m*m^v := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_right ht (by omega)).trans htm)
      _ = m^(v+1) := by rw [pow_succ,mul_comm]
      _ ≤ m^h := Nat.pow_le_pow_right hm (by omega)
      _ ≤ p := hmP
  have he : (p:ℝ)^(v-1)*((t:ℝ)*((m:ℝ)/p))^v =
      ((t:ℝ)*(m:ℝ))^v/p := by
    rw [←mul_div_assoc,div_pow]
    have hpow : (p:ℝ)^v=(p:ℝ)^(v-1)*(p:ℝ) := by
      rw [←pow_succ]; congr 1; omega
    rw [hpow]
    field_simp
  rw [he]
  apply (div_le_div_iff₀ hp0 ht0).2
  simpa only [one_mul] using (show ((t:ℝ)*(m:ℝ))^v*(t:ℝ)≤p by exact_mod_cast hnum)

/-- Upper bound on any one matching-and-bad-representation incidence pattern. -/
theorem pattern_root_bound {h p v R : ℕ} (hh : 3≤h) (hp : 0<p)
    (hv : v≤2*(4*h)*h) (hRv : R≤v) (hrank : v+4*h≤h*R) :
    let m := Nat.nthRoot h p
    let t := Nat.nthRoot (32*h*h) p
    (p:ℝ)^(v-R)*((t:ℝ)*((m:ℝ)/p))^v ≤ 1/((p:ℝ)*(t:ℝ)) := by
  let m := Nat.nthRoot h p
  let t := Nat.nthRoot (32*h*h) p
  have ⟨hm,ht,hmP,htm⟩ := nested_root_bound hh hp
  change (p:ℝ)^(v-R)*((t:ℝ)*((m:ℝ)/p))^v ≤ 1/((p:ℝ)*(t:ℝ))
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp
  have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hR : 0<R := by
    by_contra hn
    have H : R=0 := by omega
    rw [H,Nat.mul_zero] at hrank
    omega
  have hExp : v+1≤32*h*h := by nlinarith
  have hExp2 : v+h≤h*(R-1) := by
    have H : R-1+1=R := by omega
    have H' := congrArg (fun x : ℕ => h*x) H
    rw [Nat.mul_add,Nat.mul_one] at H'
    omega
  have htmh : t^(v+1)≤m^h := by
    calc
      t^(v+1)≤t^(32*h*h) := Nat.pow_le_pow_right ht hExp
      _ = (t^(32*h))^h := by rw [←pow_mul]
      _ ≤ m^h := Nat.pow_le_pow_left htm _
  have hnum : (t*m)^v*t ≤ p^(R-1) := by
    rw [mul_pow,mul_assoc,mul_comm (m^v) t,←mul_assoc,←pow_succ]
    calc
      t^(v+1)*m^v≤m^h*m^v := Nat.mul_le_mul_right _ htmh
      _ = m^(v+h) := by rw [←pow_add,Nat.add_comm]
      _ ≤ m^(h*(R-1)) := Nat.pow_le_pow_right hm hExp2
      _ = (m^h)^(R-1) := by rw [←pow_mul]
      _ ≤ p^(R-1) := Nat.pow_le_pow_left hmP _
  have he : (p:ℝ)^(v-R)*((t:ℝ)*((m:ℝ)/p))^v =
      ((t:ℝ)*(m:ℝ))^v/(p:ℝ)^R := by
    rw [←mul_div_assoc,div_pow]
    have hpow : (p:ℝ)^v=(p:ℝ)^(v-R)*(p:ℝ)^R := by
      rw [←pow_add]; congr 1; omega
    rw [hpow]
    field_simp
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have H : (t*m)^v*t*p ≤ p^R := by
    calc
      _ ≤ p^(R-1)*p := Nat.mul_le_mul_right p hnum
      _ = p^R := by rw [←pow_succ]; congr 1; omega
  have H' : ((t:ℝ)*(m:ℝ))^v*(t:ℝ)*(p:ℝ) ≤ (p:ℝ)^R := by exact_mod_cast H
  simpa only [mul_one,mul_comm,mul_left_comm,mul_assoc] using H'

/-- Polynomially many rounds with exponent 1/(32h²) suffice for the
combined finite-probability budget; no real logarithms or irrational
Bernoulli parameters occur. -/
theorem probability_budget_threshold (h : ℕ) (hh : 3≤h) (A B : ℕ) :
    ∃ T : ℕ, ∀ p : ℕ, T≤p → ∃ L : ℕ, ∃ rb pb : ℝ,
      0≤rb ∧ 0≤pb ∧
      (∀ v : ℕ,v<h → 0<v →
        (p:ℝ)^(v-1)*((L:ℝ)*((Nat.nthRoot h p:ℝ)/p))^v≤rb) ∧
      (∀ v R : ℕ,v≤2*(4*h)*h → R≤v → v+4*h≤h*R →
        (p:ℝ)^(v-R)*((L:ℝ)*((Nat.nthRoot h p:ℝ)/p))^v≤pb) ∧
      (p:ℝ)^(h*(4*h)+1)*
        (1-(1/((2:ℝ)^(h+1)*(h.factorial:ℝ)))^2/3)^L +
        (A:ℝ)*rb+(p:ℝ)*(B:ℝ)*pb<1 := by
  let D := 32*h*h
  let n := h*(4*h)+1
  let c : ℝ := 1/((2:ℝ)^(h+1)*(h.factorial:ℝ))
  let a := 1-c^2/3
  have hD : 0<D := by dsimp [D]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c≤1 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).2
    have H1 : (1:ℝ)≤2^(h+1) := one_le_pow₀ (by norm_num)
    have H2 : (1:ℝ)≤(h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
    nlinarith
  have ha0 : 0≤a := by dsimp [a]; nlinarith
  have ha1 : a<1 := by dsimp [a]; nlinarith
  have hlim : Tendsto (fun t : ℕ => (2:ℝ)^(D*n)*((t:ℝ)^(D*n)*a^t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (D*n) ha0 ha1).const_mul ((2:ℝ)^(D*n))
  have hevent : ∀ᶠ t : ℕ in atTop, (2:ℝ)^(D*n)*((t:ℝ)^(D*n)*a^t)<1/3 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hevent
  let N := max 1 (max M (3*(A+B)+1))
  refine ⟨N^D,?_⟩
  intro p hp
  let t := Nat.nthRoot D p
  let m := Nat.nthRoot h p
  have htN : N≤t := (Nat.le_nthRoot_iff (by omega)).2 hp
  have ht1 : 1≤t := (le_max_left _ _).trans htN
  have hN0 : 0<N := by dsimp [N]; omega
  have hp0 : 0<p := (pow_pos hN0 _).trans_le hp
  have hpR : (0:ℝ)<p := by exact_mod_cast hp0
  have htR : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hpt : p≤(2*t)^D := by
    exact (Nat.lt_pow_nthRoot_add_one (by omega) p).le.trans
      (Nat.pow_le_pow_left (by omega) _)
  have hpN : (p:ℝ)^n ≤ (2:ℝ)^(D*n)*(t:ℝ)^(D*n) := by
    have H : p^n≤((2*t)^D)^n := Nat.pow_le_pow_left hpt _
    rw [←pow_mul,mul_pow] at H
    exact_mod_cast H
  have htM : M≤t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans htN
  have hcover : (p:ℝ)^n*a^t < 1/3 := by
    calc
      _ ≤ (2:ℝ)^(D*n)*((t:ℝ)^(D*n)*a^t) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hpN (pow_nonneg ha0 _)
      _ < _ := hM t htM
  have hlin : 3*(A+B)+1≤t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans htN
  have hsmall : (A:ℝ)/t+(B:ℝ)/t<1/3 := by
    rw [←add_div]
    apply (div_lt_iff₀ htR).2
    have H : (3:ℝ)*((A:ℝ)+B)+1≤t := by exact_mod_cast hlin
    linarith
  refine ⟨t,1/(t:ℝ),1/((p:ℝ)*(t:ℝ)),by positivity,by positivity,?_,?_,?_⟩
  · intro v hv hv0
    exact repeat_root_bound hh hp0 hv hv0
  · intro v R hv hRv hRank
    exact pattern_root_bound hh hp0 hv hRv hRank
  · change (p:ℝ)^n*a^t + (A:ℝ)*(1/(t:ℝ)) +
        (p:ℝ)*(B:ℝ)*(1/((p:ℝ)*(t:ℝ))) < 1
    have ha : (A:ℝ)*(1/(t:ℝ))=(A:ℝ)/t := by ring
    have hb : (p:ℝ)*(B:ℝ)*(1/((p:ℝ)*(t:ℝ)))=(B:ℝ)/t := by field_simp
    rw [ha,hb]
    linarith

#print axioms repeat_root_bound
#print axioms pattern_root_bound
#print axioms probability_budget_threshold
end
end NathansonComparison

