module
public import problems.kucheriaviy_log_density.lean.GeometricArithmetic
public import problems.kucheriaviy_log_density.lean.CriticalMaximum

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset WeightedSperner

/-- The selected-prime monomial is bounded by the same rank power of any
common upper bound on the selected primes. -/
theorem selectedMonomial_le_rank_power {d Y : ℕ} (p : Fin d → ℕ)
    (hY : ∀ i, p i ≤ Y) (e : Fin d → ℕ) :
    selectedMonomial p e ≤ Y ^ (∑ i, e i) := by
  calc
    selectedMonomial p e = ∏ i, p i ^ e i := rfl
    _ ≤ ∏ i, Y ^ e i := by
      apply Finset.prod_le_prod
      intro i _
      exact Nat.pow_le_pow_left (hY i) _
    _ = _ := Finset.prod_pow_eq_pow_sum univ e Y

/-- Fill every admissible selected-prime fibre to one total number of prime
factors. The resulting exact mass is a lower bound for the optimum. -/
theorem selected_rank_fill {d N Y k : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hY0 : 0 < Y) (hY : ∀ i, p i ≤ Y)
    (z : ℝ) (B : Finset ℕ)
    (hB : ∀ b∈B, selectedRough p b ∧ b * Y^k ≤ N ∧ Omega b ≤ k) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ Primitive A ∧
      (∑ a∈A, weight z a) =
        ∑ b∈B, weight z b * rankMass (selectedRatio z p) (k - Omega b) := by
  classical
  let P : Finset (Σ _ : ℕ, Fin d → ℕ) := B.sigma (fun b => rankLayer d (k - Omega b))
  let val : (Σ _ : ℕ, Fin d → ℕ) → ℕ := fun t => t.1 * selectedMonomial p t.2
  let A := P.image val
  have hP (t : Σ _ : ℕ, Fin d → ℕ) (ht : t∈P) :
      selectedRough p t.1 ∧ t.1 * Y^k ≤ N ∧ Omega t.1 ≤ k ∧
        (∑ i, t.2 i) = k - Omega t.1 := by
    have hb := Finset.mem_sigma.mp ht
    obtain ⟨hr, hlim, homega⟩ := hB t.1 hb.1
    exact ⟨hr, hlim, homega, mem_rankLayer.mp hb.2⟩
  have hval0 (t : Σ _ : ℕ, Fin d → ℕ) (ht : t∈P) : 0 < val t := by
    exact Nat.mul_pos (hP t ht).1.1 (primeMonomial_pos hp t.2)
  have hvalN (t : Σ _ : ℕ, Fin d → ℕ) (ht : t∈P) : val t ≤ N := by
    obtain ⟨hr, hlim, homega, hs⟩ := hP t ht
    have hm := selectedMonomial_le_rank_power p hY t.2
    rw [hs] at hm
    have hm' : selectedMonomial p t.2 ≤ Y^k := hm.trans (Nat.pow_le_pow_right hY0 (Nat.sub_le _ _))
    exact (Nat.mul_le_mul_left t.1 hm').trans hlim
  have hvalΩ (t : Σ _ : ℕ, Fin d → ℕ) (ht : t∈P) : Omega (val t) = k := by
    obtain ⟨hr, hlim, homega, hs⟩ := hP t ht
    change Omega (t.1 * selectedMonomial p t.2) = k
    rw [omega_mul hr.1.ne' (primeMonomial_pos hp t.2).ne', omega_primeMonomial hp, hs]
    omega
  have hinjVal : Set.InjOn val (↑P : Set (Σ _ : ℕ, Fin d → ℕ)) := by
    intro a ha b hb he
    have ha' := (hP a ha).1
    have hb' := (hP b hb).1
    have h := rough_monomial_injective hp hinj ha'.1.ne' hb'.1.ne' ha'.2 hb'.2 he
    rcases a with ⟨a, e⟩
    rcases b with ⟨b, f⟩
    change a = b ∧ e = f at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hAsub : A ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨hval0 t ht, hvalN t ht⟩
  have hApr : Primitive A := by
    intro a ha b hb hd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    apply same_omega_of_dvd_eq (hval0 v hv).ne' hd
    exact (hvalΩ u hu).trans (hvalΩ v hv).symm
  refine ⟨A, hAsub, hApr, ?_⟩
  calc
    (∑ a∈A, weight z a) = ∑ t∈P, weight z (val t) := Finset.sum_image hinjVal
    _ = ∑ t∈P, weight z t.1 * vectorWeight (selectedRatio z p) t.2 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact weight_mul_primeMonomial z hp (hP t ht).1.1.ne' t.2
    _ = _ := by
      unfold P rankMass
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mul_sum]

/-- Lower half of the finite selected-prime sandwich. No rank maximum is
assumed attained; any admissible set of rough cores may be used. -/
theorem primitive_selected_prime_lower {d N Y k : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hY0 : 0 < Y) (hY : ∀ i, p i ≤ Y)
    (z : ℝ) (B : Finset ℕ)
    (hB : ∀ b∈B, selectedRough p b ∧ b * Y^k ≤ N ∧ Omega b ≤ k) :
    (∑ b∈B, weight z b * rankMass (selectedRatio z p) (k - Omega b)) ≤ maximumMass z N := by
  obtain ⟨A, hAsub, hApr, hMass⟩ := selected_rank_fill hp hinj hY0 hY z B hB
  rw [← hMass]
  exact mass_le_maximum z N A hAsub hApr

end
end Kucheriaviy
