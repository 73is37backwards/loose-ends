module

public import problems.zelinsky_primitive_density.lean.Limit

@[expose] public section

open Finset Filter
open scoped Topology
namespace ZelinskyPrimitive

/-- An indexed family of positive exponents; distinct new primes are unrestricted. -/
def Generator (m r : ℕ) (e : Fin r → ℕ) : Prop :=
  0<m ∧ 0<r ∧ (∀ i, 0<e i) ∧
  ∀ p : Fin r → ℕ, Function.Injective p →
    (∀ i, (p i).Prime ∧ ¬p i∣m) →
      Tau ((∏ i, p i ^ e i)*m)

/-- The direct generation relation from Zelinsky, p. 9. -/
def Generated (n : ℕ) : Prop :=
  ∃ (m r : ℕ) (e p : Fin r → ℕ),
    Generator m r e ∧ Function.Injective p ∧
    (∀ i, (p i).Prime ∧ ¬p i∣m) ∧ n=(∏ i, p i ^ e i)*m

def Primitive (n : ℕ) : Prop := Tau n ∧ ¬ Generated n

theorem primitive_one_primitive (n : ℕ) (hn : Primitive n) : OnePrimitive n := by
  refine ⟨hn.1,?_⟩
  rintro ⟨m,e,p,hgen,hp,hpm,hnm⟩
  apply hn.2
  refine ⟨m,1,fun _=>e,fun _=>p,?_,?_,?_,?_⟩
  · refine ⟨hgen.1.1,by decide,fun _=>hgen.2.1,?_⟩
    intro q hq hpr
    simpa [Fin.prod_univ_one] using hgen.2.2 (q 0) (hpr 0).1 (hpr 0).2
  · intro a b hab
    exact Subsingleton.elim _ _
  · intro i
    exact ⟨hp,hpm⟩
  · simpa [Fin.prod_univ_one] using hnm

noncomputable def literalPrimitiveFinset (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter Primitive

theorem literal_count_le (N : ℕ) : (literalPrimitiveFinset N).card ≤ (primitiveFinset N).card := by
  apply card_le_card
  intro n hn
  have hh : n≤N ∧ Primitive n := by simpa [literalPrimitiveFinset,Nat.lt_succ_iff] using hn
  exact mem_primitiveFinset.mpr ⟨hh.1,primitive_one_primitive n hh.2⟩

/-- Zelinsky (2002), Conjecture 36. The quantifiers are the epsilon definition of the limit. -/
theorem conjecture36_literal :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N,
    ((literalPrimitiveFinset n).card:ℝ)/((tauFinset n).card:ℝ)<ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := one_primitive_ratio_zero ε hε
  refine ⟨N,?_⟩
  intro n hn
  have hcard : ((literalPrimitiveFinset n).card:ℝ)≤((primitiveFinset n).card:ℝ) := by
    exact_mod_cast literal_count_le n
  exact (div_le_div_of_nonneg_right hcard (by positivity)).trans_lt (hN n hn)

theorem conjecture36_tendsto :
    Tendsto (fun n : ℕ => ((literalPrimitiveFinset n).card:ℝ)/((tauFinset n).card:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := conjecture36_literal ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hN n hn

#print axioms conjecture36_tendsto
end ZelinskyPrimitive
