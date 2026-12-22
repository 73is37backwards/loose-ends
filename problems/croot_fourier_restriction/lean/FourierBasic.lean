module

public import problems.croot_fourier_restriction.lean.CisCore
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section

theorem cis_eq_one_iff_integer (t : ℝ) :
    cis t=1 ↔ ∃ n : ℤ,t=n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨n,?_⟩
    have hh := congrArg Complex.im hn
    simp [Complex.mul_im] at hh
    have hp := Real.pi_pos
    nlinarith
  · rintro ⟨n,rfl⟩
    exact cis_int n

/-- Finite orthogonality with the positive Fourier convention. -/
theorem orthogonality (p : ℕ) (hp : 0<p) {x y : ℕ} (hx : x<p) (hy : y<p) :
    ∑ a : Fin p,cis ((a.val:ℝ)*((x:ℝ)-(y:ℝ))/p) =
      if x=y then (p:ℂ) else 0 := by
  classical
  by_cases he : x=y
  · subst y
    simp
  · simp only [he,ite_false]
    let t : ℝ := ((x:ℝ)-(y:ℝ))/p
    have ht1 : t<1 := by
      dsimp [t]
      apply (div_lt_iff₀ (by exact_mod_cast hp)).2
      have hh : (x:ℝ)<p := by exact_mod_cast hx
      linarith [Nat.cast_nonneg (α:=ℝ) y]
    have ht0 : -1<t := by
      dsimp [t]
      apply (lt_div_iff₀ (by exact_mod_cast hp)).2
      have hh : (y:ℝ)<p := by exact_mod_cast hy
      linarith [Nat.cast_nonneg (α:=ℝ) x]
    have htne : cis t≠1 := by
      intro hh
      obtain ⟨n,hn⟩ := (cis_eq_one_iff_integer _).mp hh
      have hn' : (-1:ℤ)<n ∧ n<1 := by
        constructor
        · exact_mod_cast (hn ▸ ht0 : (-1:ℝ)<n)
        · exact_mod_cast (hn ▸ ht1 : (n:ℝ)<1)
      have hn0 : n=0 := by omega
      rw [hn0,Int.cast_zero] at hn
      dsimp [t] at hn
      have hh := (div_eq_zero_iff.mp hn).resolve_right (by positivity)
      exact he (by exact_mod_cast (sub_eq_zero.mp hh))
    have hpow : cis t ^ p = 1 := by
      rw [← cis_nat]
      have h : (p:ℝ)*t=((x:ℤ)-(y:ℤ):ℤ) := by
        dsimp [t]
        push_cast
        field_simp
      rw [h,cis_int]
    calc
      _ = ∑ a∈range p,(cis t)^a := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro a ha
        rw [← cis_nat]
        congr 1
        dsimp [t]
        ring
      _ = 0 := by
        have h := geom_sum_mul (cis t) p
        rw [hpow,sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr htne)

def fourier (p : ℕ) (f : ℕ → ℂ) (a : Fin p) : ℂ :=
  ∑ x ∈ range p,f x*cis ((a.val:ℝ)/p*x)

def wiener (p : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ a : Fin p,‖fourier p f a‖

theorem fourier_zero (p : ℕ) (hp : 0<p) (f : ℕ→ℂ) :
    fourier p f ⟨0,hp⟩ = ∑ x∈range p,f x := by
  simp [fourier,cis_zero]

theorem fourier_inversion (p : ℕ) (hp : 0<p) (f : ℕ→ℂ) {x : ℕ} (hx : x<p) :
    f x = ∑ a : Fin p,(fourier p f a/(p:ℂ))*cis (-(a.val:ℝ)/p*x) := by
  classical
  symm
  simp only [fourier,div_eq_mul_inv]
  calc
    _ = ((p:ℂ)⁻¹)*∑ a : Fin p,∑ y∈range p,f y * cis ((a.val:ℝ)*((y:ℝ)-(x:ℝ))/p) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      simp only [sum_mul,mul_sum]
      apply sum_congr rfl
      intro y hy
      calc
        _ = (p:ℂ)⁻¹ * (f y * (cis ((a.val:ℝ)*(p:ℝ)⁻¹*y)*cis (-(a.val:ℝ)*(p:ℝ)⁻¹*x))) := by ring
        _ = _ := by rw [← cis_add]; congr 2; ring
    _ = ((p:ℂ)⁻¹)*∑ y∈range p,f y*(if y=x then (p:ℂ) else 0) := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [← mul_sum,orthogonality p hp (mem_range.mp hy) hx]
    _ = f x := by
      simp only [mul_ite,mul_zero]
      rw [sum_ite_eq']
      simp only [mem_range.mpr hx,ite_true]
      have hn : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
      field_simp

/-- Complex Fourier expansion of a real function controls its pairing with any function
with Fourier coefficients bounded at the nonzero frequencies. -/
theorem pairing_bound (p : ℕ) (hp : 0<p) (ψ w : ℕ→ℂ) (δ : ℝ) (_hδ : 0≤δ)
    (hreal : ∀ x,star (w x)=w x)
    (hzero : fourier p ψ ⟨0,hp⟩ = 0)
    (hclose : ∀ a : Fin p, a.val≠0 → ‖fourier p w a‖≤δ) :
    ‖∑ x∈range p,w x*ψ x‖ ≤ δ*wiener p ψ/(p:ℝ) := by
  classical
  have he : (∑ x∈range p,w x*ψ x) =
      ∑ a : Fin p,(fourier p ψ a/(p:ℂ))*
        (∑ x∈range p,w x*cis (-(a.val:ℝ)/p*x)) := by
    calc
      _ = ∑ x∈range p,∑ a : Fin p,w x*((fourier p ψ a/(p:ℂ))*cis (-(a.val:ℝ)/p*x)) := by
        apply sum_congr rfl
        intro x hx
        rw [fourier_inversion p hp ψ (mem_range.mp hx),mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        ring
  have hconj : ∀ t : ℝ,star (cis t)=cis (-t) := by
    intro t
    unfold cis
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have hn : ∀ a : Fin p, ‖∑ x∈range p,w x*cis (-(a.val:ℝ)/p*x)‖ = ‖fourier p w a‖ := by
    intro a
    have h : (∑ x∈range p,w x*cis (-(a.val:ℝ)/p*x)) = star (fourier p w a) := by
      rw [fourier,star_sum]
      apply sum_congr rfl
      intro x hx
      rw [star_mul,hreal,hconj,mul_comm]
      congr 1
      ring
    rw [h,norm_star]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : Fin p,δ*(‖fourier p ψ a‖/(p:ℝ)) := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul,norm_div,Complex.norm_natCast,hn]
      by_cases ha0 : a.val=0
      · have : a=⟨0,hp⟩ := Fin.ext ha0
        rw [this,hzero,norm_zero,zero_div,zero_mul,mul_zero]
      · rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hclose a ha0) (by positivity)
    _ = _ := by
      simp_rw [← mul_div_assoc]
      rw [← sum_div,← mul_sum]
      rfl

#print axioms fourier_inversion
#print axioms pairing_bound
end
end CrootRestriction

