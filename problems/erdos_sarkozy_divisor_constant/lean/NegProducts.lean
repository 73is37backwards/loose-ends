module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellCore
public import Mathlib.Data.Nat.Squarefree
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The selected local prime reconstructs the unique factorization of a band member. -/
theorem neg_mul_band {X B j p b:ℕ} {C:ℝ}
    (hp:Nat.Prime p) (hp3:3≤p) (hb:Squarefree b)
    (hpl:2*negS j/C<log (p:ℝ)) (hpu:log (p:ℝ)≤2*negS j)
    (hrough:∀q∈b.primeFactors,3≤q ∧ 2*negS j<log (q:ℝ))
    (hprofile:∀k:ℕ,(b.primeFactors.filter (fun q=>negBin C q=k)).card≤B)
    (hgap:negS j≤shellGap X (p*b) ∧ shellGap X (p*b)<2*negS j) :
    NegBand X C B j (p*b) ∧ negLocal (p*b) j={p} := by
  have hb0:b≠0:=hb.ne_zero
  have hnot:p∉b.primeFactors:=by
    intro H
    exact (not_lt_of_ge hpu) (hrough p H).2
  have hd:¬p∣b:=by
    intro h
    exact hnot (Nat.mem_primeFactors.mpr ⟨hp,h,hb0⟩)
  have hc:p.Coprime b:=(hp.coprime_iff_not_dvd).mpr hd
  have hfac:(p*b).primeFactors=insert p b.primeFactors:=by
    rw [Nat.primeFactors_mul hp.ne_zero hb0,hp.primeFactors]
    simp
  have hlocal:negLocal (p*b) j={p}:=by
    ext q
    simp only [negLocal,hfac,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h|h,hq⟩
      · exact h
      · exact False.elim ((not_lt_of_ge hq) (hrough q h).2)
    · rintro rfl
      exact ⟨Or.inl rfl,hpu⟩
  have hhigh:negHigh (p*b) j=b.primeFactors:=by
    ext q
    simp only [negHigh,hfac,mem_filter,mem_insert]
    constructor
    · rintro ⟨h|h,hq⟩
      · subst q
        exact False.elim ((not_lt_of_ge hpu) hq)
      · exact h
    · intro h
      exact ⟨Or.inr h,(hrough q h).2⟩
  refine ⟨⟨(Nat.squarefree_mul hc).mpr ⟨hp.squarefree,hb⟩,?_,hgap.1,hgap.2,?_,?_,?_⟩,hlocal⟩
  · intro q hq
    rw [hfac,mem_insert] at hq
    rcases hq with rfl|hq
    · exact hp3
    · exact (hrough q hq).1
  · simp [hlocal]
  · intro q hq
    rw [hlocal,mem_singleton] at hq
    subst q
    exact hpl
  · intro k
    simpa [hhigh] using hprofile k

/-- Finite product injection: reciprocal mass of distinct local primes multiplies
uniform cofactor mass.  No analytic assumptions enter this lemma. -/
theorem neg_band_harmonic_products {X B j:ℕ} {C h:ℝ}
    (P:Finset ℕ) (F:ℕ→Finset ℕ)
    (hp:∀p∈P,0<p)
    (hF:∀p∈P, h≤∑ b∈F p,(1:ℝ)/(b:ℝ))
    (hprod:∀p∈P,∀b∈F p, p*b∈Icc 1 X ∧ NegBand X C B j (p*b) ∧ negLocal (p*b) j={p}) :
    h*(∑p∈P,(1:ℝ)/(p:ℝ))≤∑ a∈(negFamily X C B {j}),(1:ℝ)/(a:ℝ) := by
  classical
  let E:=P.sigma F
  let g : Sigma (fun _ : ℕ=>ℕ)→ℕ:=fun e=>e.1*e.2
  have hinj : Set.InjOn g ↑E := by
    intro a ha b hb hab
    have ha':=mem_sigma.mp ha
    have hb':=mem_sigma.mp hb
    have hpa:negLocal (g a) j={a.1}:=(hprod a.1 ha'.1 a.2 ha'.2).2.2
    have hpb:negLocal (g b) j={b.1}:=(hprod b.1 hb'.1 b.2 hb'.2).2.2
    rw [hab,hpb] at hpa
    have he:a.1=b.1:=by simpa using hpa.symm
    have hm:a.2=b.2:=by
      change a.1*a.2=b.1*b.2 at hab
      rw [←he] at hab
      exact Nat.eq_of_mul_eq_mul_left (hp a.1 ha'.1) hab
    cases a; cases b
    simp_all
  have hsub:E.image g⊆negFamily X C B {j}:=by
    intro x hx
    obtain ⟨e,he,rfl⟩:=mem_image.mp hx
    obtain ⟨hp',hb'⟩:=mem_sigma.mp he
    obtain ⟨h1,h2,_⟩:=hprod e.1 hp' e.2 hb'
    exact mem_filter.mpr ⟨h1,⟨j,by simp,h2⟩⟩
  calc
    _ = ∑p∈P,(1:ℝ)/(p:ℝ)*h := by rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    _ ≤ ∑p∈P,(1:ℝ)/(p:ℝ)*(∑b∈F p,(1:ℝ)/(b:ℝ)) := sum_le_sum (fun p hp'=>mul_le_mul_of_nonneg_left (hF p hp') (by positivity))
    _ = ∑ e∈E,(1:ℝ)/(g e:ℝ) := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      simp only [g,Nat.cast_mul]
      ring
    _ = ∑ a∈E.image g,(1:ℝ)/(a:ℝ) := (sum_image (f:=fun a:ℕ=>(1:ℝ)/(a:ℝ)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
#print axioms neg_mul_band
#print axioms neg_band_harmonic_products
end ErdosSarkozySharp
