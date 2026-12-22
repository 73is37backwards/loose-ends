module

public import problems.erdos_hall_separable_density.lean.Density
public import problems.erdos_hall_separable_density.lean.Delta
public import problems.erdos_hall_separable_density.lean.EqualCount
public import problems.erdos_hall_separable_density.lean.Smooth

@[expose] public section
namespace ErdosHall
open Finset Filter
open scoped Topology
noncomputable section

/-- Positive integers with an interlocking positive integer. -/
def separable (n : ℕ) : Prop := 0<n ∧ ∃ m:ℕ,0<m ∧ Interlock m n

/-- Integers with no prime factor at most P. -/
def Rough (P : ℕ) : Set ℕ := {n | ∀ p:ℕ,p.Prime → p≤P → ¬p∣n}

/-- Equal-count partners and a small prime factor exclude large Δ. -/
theorem equal_partner_not_largeDelta {m n P J : ℕ} (hm:0<m) (hn:0<n)
    (hi:Interlock m n) (heq:tau m=tau n)
    (hP:0<P) (hJ:0<J) (hδ:1/(J:ℝ)<Real.log (1+1/(P:ℝ)))
    (hprime:∃ p:ℕ,p.Prime ∧ p∣n ∧ p≤P) :
    ¬LargeDelta n (2*(J+1)+1) := by
  intro h
  obtain ⟨t,ht⟩ := h
  by_cases hτ : 4≤tau n
  · have H := logWindow_card_bound n J hJ t (by
      intro a b c ha hb hc ha1 hab hbc
      have hratio := equal_tau_cluster hm hn hi hτ heq hprime
        (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1 (Nat.mem_divisors.mp hc).1 ha1 hab hbc
      have hspan := log_span_of_ratio (a:=a) (c:=c) (P:=P)
        (by omega) (by omega) hP hratio
      exact (hδ.trans hspan).le)
    omega
  · have H : (logWindow n t).card≤tau n := card_filter_le _ _
    omega

/-- The only analytic concentration input: for each fixed divisor-window
threshold, the exceptional set has density zero. -/
def MTInput : Prop := ∀ H:ℕ,HasDensity {n | ¬LargeDelta n H} 0

/-- Intermediate density reduction. The double-gap density-one theorem is
proved separately from finite CRT and prime estimates, not assumed in the
final endpoint. -/
theorem separable_density_reduction
    (hMT : MTInput)
    (hRough : ∀ ε:ℝ,0<ε → ∃ P:ℕ,∃ d:ℝ,0<P ∧ d<ε ∧ HasDensity (Rough P) d)
    (hDG : HasDensity {n:ℕ | DoubleGap n} 1) :
    HasDensity {n | separable n} 0 := by
  have hNotDG : HasDensity {n:ℕ | ¬DoubleGap n} 0 := by
    have H := hasDensity_compl hDG
    change HasDensity ({n:ℕ | DoubleGap n}ᶜ) 0
    simpa using H
  apply density_zero_of_arbitrary_small_cover
  intro ε hε
  obtain ⟨P,d,hP,hd,hR⟩ := hRough ε hε
  obtain ⟨J,hJ,hδ⟩ := exists_log_bin_count P hP
  let C : Set ℕ := {n | ¬LargeDelta n (2*(J+1)+1)} ∪ {n:ℕ | ¬DoubleGap n}
  refine ⟨Rough P,C,d,hd,hR,hasDensity_zero_union (hMT _) hNotDG,?_⟩
  intro n hn hsep
  obtain ⟨_,m,hm,hi⟩ := hsep
  by_cases hRoughN : n∈Rough P
  · exact Or.inl hRoughN
  · have hp : ∃ p:ℕ,p.Prime ∧ p∣n ∧ p≤P := by
      change ¬∀ p:ℕ,p.Prime → p≤P → ¬p∣n at hRoughN
      push Not at hRoughN
      obtain ⟨p,hp,hpP,hpd⟩ := hRoughN
      exact ⟨p,hp,hpd,hpP⟩
    right
    by_cases hτ : tau m=tau n
    · exact Or.inl (equal_partner_not_largeDelta hm hn hi hτ hP hJ hδ hp)
    · exact Or.inr (fun hDGn=>hτ (unequal_tau_impossible hm hn hi hDGn))

#print axioms equal_partner_not_largeDelta
#print axioms separable_density_reduction
end
end ErdosHall

