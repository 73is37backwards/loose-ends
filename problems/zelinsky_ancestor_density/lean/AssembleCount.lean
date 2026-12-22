module

public import problems.zelinsky_ancestor_density.lean.GoodCount
public import problems.zelinsky_ancestor_density.lean.Exceptions
public import problems.zelinsky_ancestor_density.lean.ScaleNat
public import problems.zelinsky_ancestor_density.lean.KernelChoice
public import problems.zelinsky_ancestor_density.lean.ScaleWindow

@[expose] public section

open Finset Real
namespace ZelinskyAncestor
open ZelinskyPrimitive

theorem count_decomposed (F : Finset ℕ) (X : ℕ) (C0 C1 : ℝ)
    (I : Finset ℕ) (D : ℕ→ℕ)
    (hHR : HR C0 C1) (hx : 4 ≤ X) (hD : ∀ e, 0 < D e)
    (hloglog : 0≤Real.log (Real.log X/2)+C1)
    (hF : ∀ n∈F, 0 < n ∧ n ≤ X ∧ ∃ e∈I, ∃ v u:ℕ, 0 < v ∧ 0 < u ∧
        D e∣v ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=2^e*v^2*u) :
    (F.card:ℝ)≤4*C0*X/Real.log X*
      ∑ e∈I.filter (fun e=>e < cutoffE X), (1/2:ℝ)^e/(D e:ℝ)^2*
        (∑ r∈range e, (Real.log (Real.log X)+C1)^r/(r.factorial:ℝ)) +
        2*(X.sqrt:ℝ)+(X:ℝ)/2^cutoffE X+(X:ℝ)/cutoffB X := by
  classical
  let G (n:ℕ) := ∃ e∈I.filter (fun e=>e < cutoffE X), ∃ v∈Icc 1 (cutoffB X),
      D e∣v ∧ ∃ u:ℕ, 1 < u ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=2^e*v^2*u
  have hXpos : 0 < X := by omega
  have hB : 0 < cutoffB X := iterSqrt_pos hXpos
  have hh := split_bad F X (cutoffE X) (cutoffB X) hB (fun n hn=>⟨(hF n hn).1,(hF n hn).2.1⟩) G (by
    intro n hn
    obtain ⟨_,_,e,he,v,u,hv,hu,hd,hs,hc,hn'⟩ := hF n hn
    by_cases h1 : u=1
    · exact Or.inr (Or.inl ⟨e,v,by simpa [h1] using hn'⟩)
    by_cases h2 : cutoffE X≤e
    · right;right;left
      rw [hn']
      exact (pow_dvd_pow _ h2).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    by_cases h3 : cutoffB X < v
    · right;right;right
      exact ⟨v,h3,by rw [hn'];exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)⟩
    left
    exact ⟨e,mem_filter.mpr ⟨he,by omega⟩,v,mem_Icc.mpr ⟨hv,by omega⟩,hd,u,by omega,hs,hc,hn'⟩)
  have hc := count_good (F.filter G) X C0 C1 (I.filter (fun e=>e < cutoffE X)) (cutoffB X) D hHR
      (by exact_mod_cast hx) hD hloglog (by
    intro n hn
    have hnF := (mem_filter.mp hn).1
    obtain ⟨e,he,v,hv,hd,u,hu,hs,hc,hn'⟩ := (mem_filter.mp hn).2
    have hsize := cutoff_good X e v hXpos (mem_filter.mp he).2 (mem_Icc.mp hv).2
    exact ⟨by exact_mod_cast (hF n hnF).2.1,e,he,v,hv,hd,by exact_mod_cast hsize,u,hu,hs,hc,hn'⟩)
  linarith

theorem odd_decomp (X : ℕ) (n : ℕ) (hn : n∈oddAncestorFinset X) :
    0 < n ∧ n ≤ X ∧ ∃ e∈range (X+1), ∃ v u:ℕ, 0 < v ∧ 0 < u ∧
      De e∣v ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=2^e*v^2*u := by
  have hh : n < X+1 ∧ ∃ k, Odd k ∧ Ancestor k n := by simpa [oddAncestorFinset] using hn
  obtain ⟨k,hk,hkn⟩ := hh.2
  have ht := (ancestor_tau hkn).2
  obtain ⟨e,v,u,heq,hv,hu,hs,hc,he⟩ := tau_decomposition ht
  have hvp : 0 < v := by rw [Nat.odd_iff] at hv; omega
  have hup : 0 < u := by rw [Nat.odd_iff] at hu; omega
  have heX : e ≤ X := by
    have h2e : 2^e≤n := by apply Nat.le_of_dvd ht.1;rw [heq];exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have hle : e ≤ 2^e := by
      have lem (j:ℕ) : j≤2^j := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ]
          have hpos : 0<2^j := by positivity
          omega
      exact lem e
    omega
  have hd : e+1∣v^2 := by
    by_cases h0 : e=0
    · simp [h0]
    · exact odd_ancestor_even_exponent_divides_square (heq ▸ hkn) hk (by omega) hv hu hs
  exact ⟨ht.1,by omega,e,mem_range.mpr (by omega),v,u,hvp,hup,De_dvd hvp hd,hs,hc,heq⟩

theorem even_decomp (X e n : ℕ) (hn : n∈exponentFinset e X) :
    0 < n ∧ n ≤ X ∧ ∃ e'∈({e}:Finset ℕ), ∃ v u:ℕ, 0 < v ∧ 0 < u ∧
      (1:ℕ)∣v ∧ Squarefree u ∧ u.primeFactors.card≤e' ∧ n=2^e'*v^2*u := by
  have hh : n < X+1 ∧ Tau n ∧ n.factorization 2=e := by simpa [exponentFinset] using hn
  obtain ⟨e',v,u,heq,hv,hu,hs,hc,he⟩ := tau_decomposition hh.2.1
  have hvp : 0 < v := by rw [Nat.odd_iff] at hv; omega
  have hup : 0 < u := by rw [Nat.odd_iff] at hu; omega
  exact ⟨hh.2.1.1,by omega,e',mem_singleton.mpr (he.symm.trans hh.2.2),v,u,hvp,hup,one_dvd _,hs,hc,heq⟩
end ZelinskyAncestor
