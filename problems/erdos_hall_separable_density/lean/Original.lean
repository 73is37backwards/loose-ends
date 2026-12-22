module

public import problems.erdos_hall_separable_density.lean.Paper

@[expose] public section
namespace ErdosHall
open Finset Filter
open scoped Topology Asymptotics
noncomputable section

/-- The 1978 convention: every pair of distinct divisors of either integer is
strictly separated by a divisor of the other, except for the pair consisting
of 1 and the smallest prime factor of m*n. -/
def Interlock1978 (m n : ℕ) : Prop :=
  (∀ a b : ℕ, a<b → a∣n → b∣n → ¬(a=1 ∧ b=(m*n).minFac) → ∃ d,d∣m ∧ a<d ∧ d<b) ∧
  (∀ a b : ℕ, a<b → a∣m → b∣m → ¬(a=1 ∧ b=(m*n).minFac) → ∃ d,d∣n ∧ a<d ∧ d<b)

/-- Positive integers with a positive interlocking partner in the 1978 sense. -/
def separable1978 (n : ℕ) : Prop := 0<n ∧ ∃ m:ℕ,0<m ∧ Interlock1978 m n

/-- The modern definition is at least as permissive as the 1978 one. -/
theorem Interlock1978.interlock {m n : ℕ} (h : Interlock1978 m n) : Interlock m n :=
  ⟨fun a b ha _ hda hdb hab => h.1 a b hab hda hdb (by omega),
   fun a b ha _ hda hdb hab => h.2 a b hab hda hdb (by omega)⟩

theorem separable_of_separable1978 {n : ℕ} (h : separable1978 n) : separable n := by
  obtain ⟨hn,m,hm,hi⟩ := h
  exact ⟨hn,m,hm,hi.interlock⟩

/-- Consequence of Maier and Tenenbaum (2009), Theorem 1.4, for one fixed
positive exponent c (any c below their constant γ): for almost all n, some
half-open unit window contains more than (log log n)^c logarithms of
divisors of n. -/
def MaierTenenbaumBound : Prop := ∃ c : ℝ,0<c ∧
  HasDensity {n : ℕ | ¬∃ u : ℝ,(Real.log (Real.log (n:ℝ)))^c <
    ((n.divisors.filter
      (fun d : ℕ=>u<Real.log (d:ℝ) ∧ Real.log (d:ℝ)≤u+1)).card : ℝ)} 0

/-- The fixed-threshold input used in the proof follows from that bound. -/
theorem mtInput_of_maierTenenbaumBound (h : MaierTenenbaumBound) : MTInput := by
  obtain ⟨c,hc,h⟩ := h
  intro H
  have ht : Tendsto (fun n : ℕ=>(Real.log (Real.log (n:ℝ)))^c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_gt_atTop (H:ℝ))
  refine hasDensity_zero_of_le
    (hasDensity_zero_union h (hasDensity_finite (Set.finite_Iio N))) ?_
  intro n _ hn
  by_cases hnN : n<N
  · exact Or.inr hnN
  · refine Or.inl ?_
    rintro ⟨u,hu⟩
    refine hn ⟨u,?_⟩
    have hcard : H<(n.divisors.filter
        (fun d : ℕ=>u<Real.log (d:ℝ) ∧ Real.log (d:ℝ)≤u+1)).card := by
      exact_mod_cast (hN n (by omega)).trans hu
    refine hcard.trans_le (card_le_card ?_)
    intro d hd
    rw [mem_filter] at hd
    exact mem_logWindow.2 ⟨hd.1,hd.2.1.le,hd.2.2⟩

/-- The original counting function: 1978-separable integers strictly below x. -/
def separableCount1978 (x : ℝ) : ℕ := {n : ℕ | (n:ℝ)<x ∧ separable1978 n}.ncard

theorem separableCount1978_le (x : ℝ) : separableCount1978 x≤separableCount x := by
  have hsub : {n : ℕ | (n:ℝ)<x ∧ separable1978 n} ⊆ ↑(realPrefixSet {n | separable n} x) := by
    rintro n ⟨hx,hn⟩
    exact mem_realPrefixSet.2 ⟨hn.1,hx.le,separable_of_separable1978 hn⟩
  have h := Set.ncard_le_ncard hsub (finite_toSet _)
  rwa [Set.ncard_coe_finset] at h

/-- The question as posed in 1978, A(x) = o(x), with the original definition
and strict cutoff, deduced from the published analytic estimates. -/
theorem erdos_hall_1978_littleO (hMT : MaierTenenbaumBound) (hW : MertensWeighted)
    (hS : MertensRecip) (hP : MertensProd) :
    (fun x : ℝ => (separableCount1978 x : ℝ)) =o[atTop] (fun x : ℝ => x) := by
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun x => ?_)
    (erdos_hall_A_littleO (mtInput_of_maierTenenbaumBound hMT) hW hS hP)
  simp only [Real.norm_natCast]
  exact_mod_cast separableCount1978_le x

#print axioms separable_of_separable1978
#print axioms mtInput_of_maierTenenbaumBound
#print axioms erdos_hall_1978_littleO
end
end ErdosHall
