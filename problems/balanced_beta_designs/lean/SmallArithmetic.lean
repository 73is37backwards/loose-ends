module

public import problems.balanced_beta_designs.lean.SmallGrowth
public import problems.balanced_beta_designs.lean.MassLower
public import problems.balanced_beta_designs.lean.Mass
public import problems.balanced_beta_designs.lean.Spacing
public import problems.balanced_beta_designs.lean.PrimeReciprocal
public import problems.balanced_beta_designs.lean.PrimeForce
public import problems.balanced_beta_designs.lean.FiniteBounds
public import problems.balanced_beta_designs.lean.FiniteCases
public import problems.balanced_beta_designs.lean.LaurentCap

@[expose] public section

namespace BalancedBeta
open Finset
open scoped BigOperators

/-- The factorization bounds the number of localized unit exponents by R. -/
theorem beta_unit_count {R k A F : ℕ} (a : Fin (R-1) → ℕ) (s : ℕ → ℕ)
    (hR : 0<R) (hk : 3≤k) (hA : 2*A+1≤k) (ha : ∀ i,a i≤A)
    (hfac : (R-1).factorial*R.factorial*F =
      (k+1)*∏ i : Fin (R-1), (k-a i)*(k+a i+1))
    (hloc : ∀ p : ℕ, p.Prime → p∣F → k<p^s p) :
    (unitExponents F.primeFactors s).card≤R := by
  let r := R-1
  let L : Finset (Fin r) := univ
  let H : Finset (Option (Fin r)) := univ
  let f (i : Fin r) : ℕ := k-a i
  let g (j : Option (Fin r)) : ℕ := match j with | none => k+1 | some i => k+a i+1
  have hP (p : ℕ) (hp : p∈F.primeFactors) : p.Prime ∧ p∣F := ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
  have hprod : (∏ i∈L,f i)*(∏ j∈H,g j) = (R-1).factorial*R.factorial*F := by
    change (∏ i : Fin r,f i)*(∏ j : Option (Fin r),g j)=_
    rw [Fintype.prod_option]
    dsimp [f,g]
    rw [hfac,Finset.prod_mul_distrib]
    ring
  have hFd : F∣(∏ i∈L,f i)*(∏ j∈H,g j) := by
    rw [hprod]
    exact dvd_mul_left _ _
  have hL : ∀ i∈L, 0<f i ∧ f i≤k := by
    intro i hi
    have H := ha i
    dsimp [f]; omega
  have hH : ∀ j∈H, 0<g j ∧ g j<2*k := by
    intro j hj
    cases j with
    | none => simp [g]; omega
    | some i => have H := ha i; simp [g]; omega
  have hu := unit_count_of_factorization L H f g hP (fun p hp=>hloc p (hP p hp).1 (hP p hp).2) hFd hL hH
  simpa [H,r,show R-1+1=R by omega] using hu

/-- The integer width cube condition for R≤23,k≥10000. -/
theorem small_cube_width {k r A : ℕ} (hk : 10000≤k) (hr : r≤22)
    (ha : A*(A+1)≤4*r*k) : A^3≤27*k^2 := by
  have ha2 : A^2≤4*r*k := by nlinarith only [ha]
  have hrc : 64*r^3≤729*k := by
    have hh := Nat.pow_le_pow_left hr 3
    norm_num at hh
    omega
  have H : (A^3)^2≤(27*k^2)^2 := calc
    _ = (A^2)^3 := by ring
    _ ≤ (4*r*k)^3 := Nat.pow_le_pow_left ha2 _
    _ = (64*r^3)*k^3 := by ring
    _ ≤ (729*k)*k^3 := Nat.mul_le_mul_right _ hrc
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp H

/-- The quadratic localization width for the explicit logarithm bound. -/
theorem small_quadratic_width {k r A : ℕ} (hk : 10000≤k) (hr : 0<r)
    (ha : A*(A+1)≤4*r*k) : ((k+A+1:ℕ):ℝ)-(k:ℝ) ≥ 0 ∧
      (((k+A+1:ℕ):ℝ)-(k:ℝ))^2 ≤ 9*(r:ℝ)*(k:ℝ) := by
  have hkr : 2≤r*k := by have := Nat.mul_le_mul_right k (show 1≤r by omega); simp at this; omega
  have haR : (A:ℝ)*((A:ℝ)+1)≤4*(r:ℝ)*(k:ℝ) := by exact_mod_cast ha
  have hkrR : (2:ℝ)≤(r:ℝ)*(k:ℝ) := by exact_mod_cast hkr
  push_cast
  constructor
  · nlinarith only [show (0:ℝ)≤(A:ℝ) by positivity]
  · ring_nf
    nlinarith only [haR,hkrR,sq_nonneg ((A:ℝ)-1)]

/-- Sharp enough quadratic localization width for the R=5 branch. -/
theorem five_quadratic_width {k A : ℕ} (hk : 10000≤k) (hA : 2*A+1≤k)
    (ha : A*(A+1)≤16*k) : (((k+A+1:ℕ):ℝ)-(k:ℝ))^2≤25*(k:ℝ) := by
  have haR : (A:ℝ)*((A:ℝ)+1)≤16*(k:ℝ) := by exact_mod_cast ha
  have hAR : (2:ℝ)*A+1≤k := by exact_mod_cast hA
  have hkR : (10000:ℝ)≤k := by exact_mod_cast hk
  push_cast
  ring_nf
  nlinarith only [haR,hAR,hkR]

theorem no_small_arithmetic {k R A : ℕ} (hL : Laurent)
    (hR5 : 5≤R) (hR23 : R≤23)
    (hparam : ∃ m : ℕ, 2≤m ∧ k=R*((R+1)*m+2))
    (hstein : ∀ j≤R,(R+j).choose j ∣ (k-R+j).choose j)
    (hA : 2*A+1≤k) (hmax : A*(A+1)≤4*(R-1)*k)
    (a : Fin (R-1) → ℕ) (ha : ∀ i,a i≤A)
    (hw : ∀ i, a i*(a i+1)≤4*(R-1)*k)
    (hfac : (R-1).factorial*R.factorial*(Phi k R) =
      (k+1)*∏ i : Fin (R-1), (k-a i)*(k+a i+1))
    (hsq : Squarefree (Phi k R)) (s : ℕ→ℕ)
    (hloc : ∀ p : ℕ, p.Prime → p∣Phi k R → 0<s p ∧ k<p^s p ∧ p^s p≤k+A+1) : False := by
  by_cases hk0 : k<10000
  · obtain ⟨m,hm,hk⟩ := hparam
    exact small_k_impossible hR5 hR23 hm hk hk0 hmax hsq (fun p hp hpd=>⟨s p,(hloc p hp hpd).2⟩)
  have hk : 10000≤k := by omega
  let r := R-1
  let F := Phi k R
  let M := k+A+1
  have hrR : r+1=R := by dsimp [r]; omega
  have hrpos : 0<r := by dsimp [r]; omega
  have hr22 : r≤22 := by dsimp [r]; omega
  have hM : 1<M := by dsimp [M]; omega
  have hF : 0<F := Nat.pos_of_ne_zero hsq.ne_zero
  have hpF (p : ℕ) (hp : p∈F.primeFactors) : p.Prime ∧ p∣F :=
    ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
  have hpos (p : ℕ) (hp : p∈F.primeFactors) : 0<s p := (hloc p (hpF p hp).1 (hpF p hp).2).1
  have hlo (p : ℕ) (hp : p∈F.primeFactors) : k<p^s p := (hloc p (hpF p hp).1 (hpF p hp).2).2.1
  have hhi (p : ℕ) (hp : p∈F.primeFactors) : p^s p≤M := (hloc p (hpF p hp).1 (hpF p hp).2).2.2
  have hunit := beta_unit_count a s (by omega : 0<R) (by omega : 3≤k) hA ha hfac
    (fun p hp hpd=>(hloc p hp hpd).2.1)
  have hAwidth : M-k-1=A := by dsimp [M]; omega
  have hA2 : A^2≤4*r*k := by change A*(A+1)≤4*r*k at hmax; nlinarith only [hmax]
  have hcop := localized_gcd_le_two (fun p hp=>(hpF p hp).1) hpos hlo hhi
    (by rw [hAwidth]; exact small_cube_width hk hr22 hmax)
  obtain ⟨D,n2,n,den,hD,hDsq,hn2,hR_n2,hden,hn,hn5,hnlarge,hbase⟩ :=
    small_mass_comparison R hR5 hR23
  have hsqcnt : (squareExponents F.primeFactors s).card≤n2 := by
    apply square_count_of_width (by omega : 4≤k) hn2 (fun p hp=>(hpF p hp).1) hlo hhi
    rw [hAwidth]
    have hh : 4*r≤16*n2^2 := by change r≤4*n2^2 at hR_n2; omega
    exact hA2.trans (Nat.mul_le_mul_right _ hh)
  have hfac' : r.factorial*(r+1).factorial*F=(k+1)*∏ i : Fin r,(k-a i)*(k+a i+1) := by
    simpa [hrR] using hfac
  have hFl := sphere_factor_lower a (fun i=>(ha i).trans (by omega)) hw hfac'
  have hbase' : (10000^(r+1)*(10000+1-4*r)^r)^den>
      (r.factorial*(r+1).factorial)^den*(10000+D)^n := by
    rw [hrR,show 10000+1-4*r=10000-4*(R-1)+1 by dsimp [r]; omega]
    exact hbase
  have hpow : M^n < F^den := integer_mass_growth hk (by decide : 0<(10000:ℕ))
    (by omega : 4*r≤10000+1) hrpos hmax hD hDsq hden (by
      rw [show 2*r+1=2*R-1 by dsimp [r]; omega]; exact hn.le) hbase' hFl
  have hlog := log_sphere_le_mass s hsq (fun p hp=>⟨hpos p hp,hhi p hp⟩)
  have hS : reciprocalMass F.primeFactors s≤(n:ℝ)/(den:ℝ) := by
    by_cases h5 : R=5
    · have hEven : Even k := by
        obtain ⟨m,hm,hmk⟩ := hparam
        refine ⟨5*(3*m+1),?_⟩
        rw [hmk,h5]; ring
      have hdvd : 56∣(k-2).choose 3 := by
        have H := hstein 3 (by omega)
        rw [h5,show k-5+3=k-2 by omega] at H
        norm_num [Nat.choose] at H
        exact H
      have h2F : 2∣F := by
        dsimp [F]; rw [h5,Phi]
        exact PrimeForce.two_dvd_sphere_five (by omega) hEven hdvd
      have h2mem : 2∈F.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2F,hF.ne'⟩
      have hcap (p : ℕ) (hp : p∈F.primeFactors) (hp2 : p≠2) : s p≤5045 := by
        have hw5 : ((M:ℝ)-(k:ℝ))^2≤25*(k:ℝ) := by
          change (((k+A+1:ℕ):ℝ)-(k:ℝ))^2≤25*(k:ℝ)
          apply five_quadratic_width hk hA
          simpa [h5] using hmax
        exact (laurent_cap_R5 hL (hpF p hp).1 hp2 (hpos p hp) (hpos 2 h2mem)
          (by exact_mod_cast hk) hw5 (by exact_mod_cast hlo p hp) (by exact_mod_cast hhi p hp)
          (by exact_mod_cast hlo 2 h2mem) (by exact_mod_cast hhi 2 h2mem)).le
      have hs14 : 14≤s 2 := by
        by_contra! hh
        have H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show s 2≤13 by omega)
        norm_num at H
        have HH := hlo 2 h2mem
        omega
      have hsq1 : (squareExponents F.primeFactors s).card≤1 := by
        apply square_count_of_width (by omega : 4≤k) (by decide : 0<(1:ℕ)) (fun p hp=>(hpF p hp).1) hlo hhi
        rw [hAwidth]
        simpa [r,h5] using hA2
      have H := reciprocal_mass_upper_except_bound hpos hcap (by decide : 0<(14:ℕ)) hs14 hcop
      have hunit5 : (unitExponents F.primeFactors s).card≤5 := by simpa [F,h5] using hunit
      have hUr : ((unitExponents F.primeFactors s).card:ℝ)≤5 := by exact_mod_cast hunit5
      have hSr : ((squareExponents F.primeFactors s).card:ℝ)≤1 := by exact_mod_cast hsq1
      have hpMass : oddPrimeMass 5045<1.907 := by simpa [oddPrimeMass] using odd_prime_reciprocal_5045
      obtain ⟨hn',hden'⟩ := hn5 h5
      rw [hn',hden']
      norm_num
      linarith
    · have hR6 : 6≤R := by omega
      obtain ⟨q,t,g,hq,hq31,ht,hg,hgP,hgR,hRmod,_⟩ := forced_small R hR6 hR23
      have hqD : q∣F := by
        dsimp [F,Phi]
        apply PrimeForce.prime_dvd_sphere hq hg hgP _ (by omega : R≤k) (hstein g hgR)
        have HH := Nat.mod_lt R (pow_pos hq.pos t)
        omega
      have hqmem : q∈F.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqD,hF.ne'⟩
      have hq3 : 3≤s q := by
        by_contra! hh
        have H1 := Nat.pow_le_pow_right hq.pos (show s q≤2 by omega)
        have H2 := Nat.pow_le_pow_left hq31 2
        norm_num at H2
        have HH := hlo q hqmem
        omega
      have hwidth : ((M:ℝ)-(k:ℝ))^2≤9*(r:ℝ)*(k:ℝ) := (small_quadratic_width hk hrpos hmax).2
      have hcap (p : ℕ) (hp : p∈F.primeFactors) (hpq : p≠q) : s p≤25000 := by
        exact (laurent_cap_small hL (hpF p hp).1 hq hpq (hpos p hp) (hpos q hqmem)
          (by exact_mod_cast hk) (by exact_mod_cast hrpos) (by exact_mod_cast hr22) hq31 hwidth
          (by exact_mod_cast hlo p hp) (by exact_mod_cast hhi p hp)
          (by exact_mod_cast hlo q hqmem) (by exact_mod_cast hhi q hqmem)).le
      have H := reciprocal_mass_upper_except hpos hcap hq3 hcop
      have hUr : ((unitExponents F.primeFactors s).card:ℝ)≤R := by exact_mod_cast hunit
      have hSr : ((squareExponents F.primeFactors s).card:ℝ)≤n2 := by exact_mod_cast hsqcnt
      have hpMass : oddPrimeMass 25000<2.1 := by simpa [oddPrimeMass] using odd_prime_reciprocal_25000
      obtain ⟨hn',hden'⟩ := hnlarge hR6
      rw [hn',hden']
      push_cast
      linarith
  exact mass_growth_contradiction hF hM hden hpow hlog hS

end BalancedBeta
