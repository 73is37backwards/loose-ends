module

public import problems.balanced_beta_designs.lean.Spacing
public import problems.balanced_beta_designs.lean.MassLower
public import problems.balanced_beta_designs.lean.PrimeForce
public import problems.balanced_beta_designs.lean.LaurentCap
public import problems.balanced_beta_designs.lean.FiniteCases
public import problems.balanced_beta_designs.lean.FiniteBounds
public import problems.balanced_beta_designs.lean.SmallArithmetic
public import problems.balanced_beta_designs.lean.LargeMass
public import problems.balanced_beta_designs.lean.HarmonicOdd
public import problems.balanced_beta_designs.lean.AxlerPair
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace BalancedBeta
open Finset Real
open scoped BigOperators

/-- The factor-bound width gives a squared interval bound for every k≥2. -/
theorem large_quadratic_width {k r A : ℕ} (hk : 2≤k) (hr : 0<r)
    (ha : A*(A+1)≤4*r*k) : (((k+A+1:ℕ):ℝ)-(k:ℝ))^2≤9*(r:ℝ)*(k:ℝ) := by
  have hkr : 2≤r*k := by
    have H := Nat.mul_le_mul_right k (show 1≤r by omega)
    simp at H
    omega
  have haR : (A:ℝ)*((A:ℝ)+1)≤4*(r:ℝ)*(k:ℝ) := by exact_mod_cast ha
  have hkrR : (2:ℝ)≤(r:ℝ)*(k:ℝ) := by exact_mod_cast hkr
  push_cast
  ring_nf
  nlinarith only [haR,hkrR,sq_nonneg ((A:ℝ)-1)]

/-- The Fisher lower bound forces all root indices below half the block size. -/
theorem large_half_width {R k A : ℕ} (hR : 24≤R) (hk : 2*R*(R+2)≤k)
    (ha : A*(A+1)≤4*(R-1)*k) : 2*A+1≤k := by
  have h16 : 16*(R-1)<k := by
    have hR' : R-1≤R := by omega
    have haux : 16*R < 2*R*(R+2) := by
      have H := Nat.mul_lt_mul_of_pos_left (show 8<R+2 by omega) (show 0<2*R by omega)
      nlinarith only [H]
    exact (lt_of_le_of_lt (Nat.mul_le_mul_left 16 hR') haux).trans_le hk
  have hkpos : 0<k := by omega
  by_contra! hbad
  have H := Nat.pow_le_pow_left (show k≤2*A by omega) 2
  have ha2 : A^2≤4*(R-1)*k := by nlinarith only [ha]
  have H' := Nat.mul_lt_mul_of_pos_right h16 hkpos
  nlinarith only [H,ha2,H']

/-- A prime in (R,4R/3] is a forced divisor of the literal sphere size. -/
theorem comparison_prime_dvd_phi {p R k : ℕ} (hp : p.Prime) (hRp : R<p)
    (hpR : 3*p≤4*R) (hk : R≤k)
    (hsteiner : ∀ j≤R, (R+j).choose j ∣ (k-R+j).choose j) : p∣Phi k R := by
  let g := p-R
  have hg : 0<g := by dsimp [g]; omega
  have hgR : g≤R := by dsimp [g]; omega
  have hmod : R%p+g=p := by dsimp [g]; rw [Nat.mod_eq_of_lt hRp]; omega
  have h4 : 4*g≤p^1 := by dsimp [g]; rw [pow_one]; omega
  have hh : R%p^1+g=p^1 := by simpa using hmod
  simpa only [Phi] using PrimeForce.prime_dvd_sphere hp hg h4 hh hk (hsteiner g hgR)

/-- Large block size ensures distinct localized exponents share no divisor ≥3. -/
theorem large_cube_width {k R A : ℕ} (hR : 24≤R) (hk : (R:ℝ)^4/2<k)
    (ha : A*(A+1)≤4*(R-1)*k) : A^3≤27*k^2 := by
  let r := R-1
  have hrR : r≤R := by dsimp [r]; omega
  have hkN : R^4<2*k := by
    have H : (R:ℝ)^4<2*(k:ℝ) := by linarith
    exact_mod_cast H
  have h4 : 4*r^3≤R^4 := calc
    _ ≤ R*R^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hrR 3)
    _ = _ := by ring
  have hcoef : 64*r^3≤729*k := by omega
  have ha2 : A^2≤4*r*k := by dsimp [r]; nlinarith only [ha]
  have H : (A^3)^2≤(27*k^2)^2 := calc
    _ = (A^2)^3 := by ring
    _ ≤ (4*r*k)^3 := Nat.pow_le_pow_left ha2 _
    _ = (64*r^3)*k^3 := by ring
    _ ≤ (729*k)*k^3 := Nat.mul_le_mul_right _ hcoef
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp H

/-- A suitable integral square count bound costs at most one extra half in
reciprocal mass. -/
theorem large_square_budget {R : ℕ} (hR : 24≤R) :
    ∃ N : ℕ, 0<N ∧ R-1≤4*N^2 ∧ (N:ℝ)≤sqrt (R:ℝ)/2+1 := by
  let t := Nat.sqrt (R-1)
  let N := (t+2)/2
  have hN : 0<N := by dsimp [N]; omega
  have ht1 : t+1≤2*N := by dsimp [N]; omega
  have ht2 : 2*N≤t+2 := by dsimp [N]; omega
  have hr : R-1<(t+1)^2 := by
    dsimp [t]
    exact Nat.lt_succ_sqrt' _
  have h4 : R-1≤4*N^2 := by
    have H:=Nat.pow_le_pow_left ht1 2
    nlinarith only [hr,H]
  have htsq : t^2≤R := (Nat.sqrt_le' (R-1)).trans (by omega)
  have htsqR : (t:ℝ)^2≤(R:ℝ) := by exact_mod_cast htsq
  have hRt : 0≤(R:ℝ) := by positivity
  have hrt : (t:ℝ)≤sqrt (R:ℝ) := by
    apply (Real.le_sqrt (by positivity : 0≤(t:ℝ)) hRt).mpr
    exact htsqR
  have ht2R : 2*(N:ℝ)≤(t:ℝ)+2 := by exact_mod_cast ht2
  exact ⟨N,hN,h4,by linarith⟩

/-- No large-radius parameter tuple can satisfy the exact integer sphere
factorization, root bound, Steiner divisibilities and squarefree localization.
The only analytic premises are the explicitly stated Axler and Laurent estimates. -/
theorem beta_large_impossible (hL : Laurent) (hAx : Axler) {R k A F : ℕ}
    (a : Fin (R-1) → ℕ) (s : ℕ → ℕ)
    (hR : 24≤R) (hk : 2*R*(R+2)≤k) (hF : F=Phi k R) (hSq : Squarefree F)
    (ha : ∀ i, a i≤A) (hA : A*(A+1)≤4*(R-1)*k)
    (hfac : (R-1).factorial*R.factorial*F = (k+1)*∏ i : Fin (R-1), (k-a i)*(k+a i+1))
    (hsteiner : ∀ j≤R, (R+j).choose j ∣ (k-R+j).choose j)
    (hloc : ∀ p : ℕ, p.Prime → p∣F → 0<s p ∧ k<p^s p ∧ p^s p≤k+A+1) : False := by
  let r := R-1
  let M := k+A+1
  let P := F.primeFactors
  have hr : 0<r := by dsimp [r]; omega
  have hrR : (r:ℝ)=(R:ℝ)-1 := by dsimp [r]; rw [Nat.cast_sub (by omega : 1≤R)]; norm_num
  have hkle : R≤k := calc
    R = 1*R := by simp
    _ ≤ (2*(R+2))*R := Nat.mul_le_mul_right R (by omega)
    _ = 2*R*(R+2) := by ring
    _ ≤ k := hk
  have hk2 : 2≤k := by omega
  have hhalf := large_half_width hR hk hA
  have hw := large_quadratic_width (r:=r) hk2 hr hA
  have hwR : ((M:ℝ)-k)^2≤9*((R:ℝ)-1)*k := by
    rw [←hrR]
    exact hw
  obtain ⟨p,q,hp,hq,hRp,hpq,hqR⟩ : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ R<p ∧ p<q ∧
      (q:ℝ)≤4*(R:ℝ)/3 := by
    by_cases h : R≤396
    · obtain ⟨p,q,hp,hq,hpR,hpq,hqR⟩ := comparison_primes_finite R hR h
      have H : 3*(q:ℝ)≤4*(R:ℝ) := by exact_mod_cast hqR
      exact ⟨p,q,hp,hq,hpR,hpq,by linarith⟩
    · exact axler_pair hAx (by omega)
  have hqRn : 3*q≤4*R := by
    have H : 3*(q:ℝ)≤4*(R:ℝ) := by linarith
    exact_mod_cast H
  have hpRn : 3*p≤4*R := by omega
  have hpF : p∣F := by rw [hF]; exact comparison_prime_dvd_phi hp hRp hpRn hkle hsteiner
  have hRq : R<q := by omega
  have hqF : q∣F := by rw [hF]; exact comparison_prime_dvd_phi hq hRq hqRn hkle hsteiner
  have hF0 : F≠0 := hSq.ne_zero
  have hpP : p∈P := Nat.mem_primeFactors.mpr ⟨hp,hpF,hF0⟩
  have hqP : q∈P := Nat.mem_primeFactors.mpr ⟨hq,hqF,hF0⟩
  have hspos (b : ℕ) (hb : b∈P) : 0<s b :=
    (hloc b (Nat.mem_primeFactors.mp hb).1 (Nat.mem_primeFactors.mp hb).2.1).1
  have hslo (b : ℕ) (hb : b∈P) : k<b^s b :=
    (hloc b (Nat.mem_primeFactors.mp hb).1 (Nat.mem_primeFactors.mp hb).2.1).2.1
  have hshi (b : ℕ) (hb : b∈P) : b^s b≤M :=
    (hloc b (Nat.mem_primeFactors.mp hb).1 (Nat.mem_primeFactors.mp hb).2.1).2.2
  have hsloR (b : ℕ) (hb : b∈P) : (k:ℝ)<(b:ℝ)^s b := by exact_mod_cast hslo b hb
  have hshiR (b : ℕ) (hb : b∈P) : (b:ℝ)^s b≤(M:ℝ) := by exact_mod_cast hshi b hb
  have hkBig := beta_large_k_lower_from_pair hR hk hRp hpq hqR hwR
    (hsloR p hpP) (hshiR p hpP) (hsloR q hqP) (hshiR q hqP)
  have hRR : (24:ℝ)≤R := by exact_mod_cast hR
  have hRpR : (R:ℝ)<p := by exact_mod_cast hRp
  have hRqR : (R:ℝ)<q := by exact_mod_cast hRq
  have hpqR : (p:ℝ)≤q := by exact_mod_cast hpq.le
  have hpBound : (p:ℝ)≤4*(R:ℝ)/3 := hpqR.trans hqR
  have hcapR (b : ℕ) (hb : b∈P) : (s b:ℝ)<9000*log (R:ℝ) := by
    have hbprime := (Nat.mem_primeFactors.mp hb).1
    have hrpos : (0:ℝ)<(r:ℝ) := by exact_mod_cast hr
    have hrle : (r:ℝ)≤R := by linarith
    by_cases hbp : b=p
    · subst b
      exact laurent_cap_large hL hp hq hpq.ne (hspos p hpP) (hspos q hqP)
        hRR hrpos hrle hkBig hRqR hqR hw (hsloR p hpP) (hshiR p hpP) (hsloR q hqP) (hshiR q hqP)
    · exact laurent_cap_large hL hbprime hp hbp (hspos b hb) (hspos p hpP)
        hRR hrpos hrle hkBig hRpR hpBound hw (hsloR b hb) (hshiR b hb) (hsloR p hpP) (hshiR p hpP)
  let X := 9000*log (R:ℝ)
  let N := ⌊X⌋₊
  have hlogR : log (2:ℝ)≤log (R:ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hX : 1≤X := by dsimp [X]; linarith [Real.log_two_gt_d9]
  have hN : 1≤N := Nat.le_floor (by simpa using hX)
  have hcap (b : ℕ) (hb : b∈P) : s b≤N := Nat.le_floor (hcapR b hb).le
  have hwidthId : M-k-1=A := by dsimp [M]; omega
  have hcub := large_cube_width hR hkBig hA
  have hcop := localized_gcd_le_two (P:=P) (s:=s)
    (fun b hb=>(Nat.mem_primeFactors.mp hb).1) hspos hslo hshi
    (by simpa only [hwidthId] using hcub)
  have hunit := beta_unit_count a s (by omega : 0<R) (by omega : 3≤k) hhalf ha hfac
    (fun b hb hbd=>(hloc b hb hbd).2.1)
  obtain ⟨Q,hQ,hQr,hQreal⟩ := large_square_budget hR
  have hAsq : A^2≤4*r*k := by dsimp [r]; nlinarith only [hA]
  have hwidthSq : (M-k-1)^2≤16*Q^2*k := by
    rw [hwidthId]
    calc
      _ ≤ 4*r*k := hAsq
      _ ≤ 4*(4*Q^2)*k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hQr)
      _ = _ := by ring
  have hsquares := square_count_of_width (by omega : 4≤k) hQ
    (fun b hb=>(Nat.mem_primeFactors.mp hb).1) hslo hshi hwidthSq
  have hmass := reciprocal_mass_upper (P:=P) (s:=s) (N:=N) hspos hcap hcop
  have hNle : (N:ℝ)≤X := Nat.floor_le (by linarith)
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : log (N:ℝ)≤log X := Real.log_le_log hNpos hNle
  have hodd : oddPrimeMass N≤log (N:ℝ)/2 := by
    simpa [oddPrimeMass] using odd_prime_reciprocal_log N hN
  have hunitR : ((unitExponents P s).card:ℝ)≤R := by exact_mod_cast hunit
  have hsqR : ((squareExponents P s).card:ℝ)≤Q := by exact_mod_cast hsquares
  have hmassUpper : reciprocalMass P s≤(R:ℝ)+sqrt (R:ℝ)/4+0.75+0.5*log (9000*log (R:ℝ)) := by
    change log (N:ℝ)≤log (9000*log (R:ℝ)) at hlogN
    linarith only [hmass,hunitR,hsqR,hQreal,hodd,hlogN]
  have hmassLower : log (F:ℝ)≤reciprocalMass P s*log (M:ℝ) := by
    simpa [reciprocalMass,P] using log_sphere_le_mass s hSq (fun b hb=>⟨hspos b hb,hshi b hb⟩)
  have hAall : ∀ i, a i*(a i+1)≤4*(R-1)*k := by
    intro i
    exact (Nat.mul_le_mul (ha i) (by have := ha i; omega)).trans hA
  have hkAall : ∀ i, a i≤k := fun i=>(ha i).trans (by omega)
  have hrr : r+1=R := by dsimp [r]; omega
  have hfac' : r.factorial*(r+1).factorial*F = (k+1)*∏ i : Fin r, (k-a i)*(k+a i+1) := by
    simpa only [hrr] using hfac
  have hprod := sphere_factor_lower a hkAall hAall hfac'
  have h4r : 4*(R-1)≤k := calc
    _ ≤ 4*R := Nat.mul_le_mul_left 4 (by omega)
    _ ≤ (2*(R+2))*R := Nat.mul_le_mul_right R (by omega)
    _ = 2*R*(R+2) := by ring
    _ ≤ k := hk
  have hshift : k+1-4*(R-1)=k-4*(R-1)+1 := by omega
  have hprod' : k^R*(k-4*(R-1)+1)^(R-1)≤F*((R-1).factorial*R.factorial) := by
    change k^(R-1+1)*(k+1-4*(R-1))^(R-1)≤(R-1).factorial*(R-1+1).factorial*F at hprod
    rw [show R-1+1=R by omega,hshift] at hprod
    exact hprod.trans_eq (by ring)
  exact beta_large_mass_contradiction hR hkBig (by dsimp [M]; omega) hwR (Nat.pos_of_ne_zero hF0)
    hprod' hmassLower hmassUpper

#print axioms beta_large_impossible

end BalancedBeta
