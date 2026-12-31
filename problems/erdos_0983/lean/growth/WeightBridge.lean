module
public import problems.erdos_0983.lean.growth.UpperGate
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

noncomputable def pairWeight (n P : ℕ) (K : ℝ) : ℝ :=
  exp (-(1-log K/log (2*(P:ℝ)))*2*(log (n:ℝ)-log (P:ℝ)))

theorem rough_weight_lower {n y P a b : ℕ} {K : ℝ}
    (hy : 2≤y) (hK : 1≤K) (hKy : K≤y)
    (hP : 0<P) (ha : a∈Icc 1 n) (hb : b∈Icc 1 n)
    (he : a.maxPrimeFac=b.maxPrimeFac)
    (hya : y<a.maxPrimeFac) (hPq : P≤a.maxPrimeFac)
    (hqa : a.maxPrimeFac<2*P) :
    pairWeight n P K≤∏ p∈roughPairs y (a,b), K/(p:ℝ) := by
  let q := a.maxPrimeFac
  have ha0 := (mem_Icc.mp ha).1
  have hb0 := (mem_Icc.mp hb).1
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt
    (by have H := Nat.maxPrimeFac_le (n:=a); omega)
  have hqA : q∈a.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,Nat.maxPrimeFac_dvd,by omega⟩
  have hqB : q∈b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,by change a.maxPrimeFac ∣ b; rw [he]; exact Nat.maxPrimeFac_dvd,by omega⟩
  have hF : lowSupport y a⊆a.primeFactors := filter_subset _ _
  have hG : lowSupport y b⊆b.primeFactors := filter_subset _ _
  have hqF : q∉lowSupport y a := fun h => (mem_filter.mp h).2.2 rfl
  have hqG : q∉lowSupport y b := fun h => (mem_filter.mp h).2.2 he
  have hV := union_support_log_bound ha0 hb0 (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 hP hPq
    hqA hqB (lowSupport y a) (lowSupport y b) hF hG hqF hqG
  have h2P : 1<(2*(P:ℝ)) := by exact_mod_cast (show 1<2*P by omega)
  have hK2P : K≤2*(P:ℝ) := by
    exact hKy.trans (by exact_mod_cast (show y≤2*P by omega))
  have hlogK : log K≤log (2*(P:ℝ)) := Real.log_le_log (by linarith) hK2P
  have H := weighted_product_lower (roughPairs y (a,b)) hK (Real.log_pos h2P) hlogK
    (by
      intro p hp
      rcases mem_union.mp hp with hp|hp
      · have H := Nat.prime_of_mem_primeFactors (hF hp)
        refine ⟨H.pos,Real.log_le_log (by exact_mod_cast H.pos) ?_⟩
        exact_mod_cast ((Nat.le_maxPrimeFac (by omega : a≠0) H (Nat.dvd_of_mem_primeFactors (hF hp))).trans hqa.le)
      · have H := Nat.prime_of_mem_primeFactors (hG hp)
        refine ⟨H.pos,Real.log_le_log (by exact_mod_cast H.pos) ?_⟩
        have J := Nat.le_maxPrimeFac (by omega : b≠0) H (Nat.dvd_of_mem_primeFactors (hG hp))
        rw [←he] at J
        exact_mod_cast J.trans hqa.le) hV
  unfold pairWeight
  convert H using 2
  ; ring

end Erdos983Intermediate.Growth
