module

public import problems.erdos_erdelyi_markov_gap.lean.Definitions
public import problems.erdos_erdelyi_markov_gap.lean.TailArithmetic
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace MarkovGap

open Polynomial Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Homogeneous form of the classical complex Markov inequality.
Only positive bounds are needed for the cutoff proof. -/
theorem markov_homogeneous (hMarkov : ClassicalMarkov)
    {p : ℂ[X]} {n : ℕ} {M : ℝ} (hM : 0<M) (hdeg : p.natDegree≤n)
    (hb : ∀ x:ℝ,x∈Set.Icc (-1) 1 → ‖p.eval (x:ℂ)‖≤M) :
    ∀ x:ℝ,x∈Set.Icc (-1) 1 → ‖p.derivative.eval (x:ℂ)‖≤(n:ℝ)^2*M := by
  let s : ℂ[X] := C ((M:ℂ)⁻¹)*p
  have hsdeg : s.natDegree≤n := (natDegree_C_mul_le _ _).trans hdeg
  have hnorm : ‖(M:ℂ)⁻¹‖ = M⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hM.le]
  have hsb : Bounded s := by
    intro x hx
    unfold s
    rw [eval_mul,eval_C,norm_mul,hnorm,←div_eq_inv_mul]
    exact (div_le_one hM).2 (hb x hx)
  intro x hx
  have hh := hMarkov n s hsdeg hsb x hx
  unfold s at hh
  rw [derivative_C_mul,eval_mul,eval_C,norm_mul,hnorm,←div_eq_inv_mul] at hh
  exact (div_le_iff₀ hM).mp hh

/-- A Chebyshev expansion whose upper-degree coefficients have uniformly
small total mass can be truncated, with the norm of the tail controlled
by that mass. Then Markov's inequality is applied separately to both pieces. -/
theorem finite_truncation (hMarkov : ClassicalMarkov)
    (hCheb : ∀ j, Bounded (cheb j))
    {n m : ℕ} {p : ℂ[X]} (coeff : ℕ→ℂ)
    (hp : p=∑j∈range (n+1), Polynomial.C (coeff j)*cheb j)
    (hb : Bounded p) {A ε : ℝ} (hA : 0≤A) (hε : 0<ε)
    (hsmall : ∀ j≤n, m<j → ‖coeff j‖≤A)
    (hmass : ((n:ℝ)+1)*A≤ε) :
    ∀ x:ℝ,x∈Set.Icc (-1) 1 →
      ‖p.derivative.eval (x:ℂ)‖≤(m:ℝ)^2*(1+ε)+(n:ℝ)^2*ε := by
  let L : Finset ℕ := (range (n+1)).filter (fun j=>j≤m)
  let H : Finset ℕ := (range (n+1)).filter (fun j=>m<j)
  let u : ℂ[X] := ∑j∈L, Polynomial.C (coeff j)*cheb j
  let v : ℂ[X] := ∑j∈H, Polynomial.C (coeff j)*cheb j
  have hsplit : p=u+v := by
    unfold u v L H
    rw [hp,← sum_filter_add_sum_filter_not (range (n+1)) (fun j=>j≤m)]
    simp only [not_le]
  have hudeg : u.natDegree≤m := by
    unfold u
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((cheb_natDegree j).le.trans (mem_filter.mp hj).2)
  have hvdeg : v.natDegree≤n := by
    unfold v
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((cheb_natDegree j).le.trans
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)))
  have hvnorm : ∀ x:ℝ,x∈Set.Icc (-1) 1 → ‖v.eval (x:ℂ)‖≤ε := by
    intro x hx
    unfold v
    rw [eval_finsetSum]
    simp only [eval_mul,eval_C]
    calc
      _ ≤ ∑ j∈H, ‖coeff j*(cheb j).eval (x:ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j∈H, A := by
        apply sum_le_sum
        intro j hj
        have hjn : j≤n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
        have hjm : m<j := (mem_filter.mp hj).2
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hCheb j x hx)).trans (hsmall j hjn hjm)
      _ = (H.card:ℝ)*A := by simp [nsmul_eq_mul]
      _ ≤ ((n:ℝ)+1)*A := by
        apply mul_le_mul_of_nonneg_right _ hA
        have hh : H.card≤n+1 := by simpa [H] using card_le_card (filter_subset (fun j=>m<j) (range (n+1)))
        exact_mod_cast hh
      _ ≤ ε := hmass
  have hunorm : ∀ x:ℝ,x∈Set.Icc (-1) 1 → ‖u.eval (x:ℂ)‖≤1+ε := by
    intro x hx
    have he : u=p-v := by rw [hsplit]; ring
    rw [he,eval_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hb x hx) (hvnorm x hx))
  intro x hx
  have hu := markov_homogeneous hMarkov (by linarith : 0<1+ε) hudeg hunorm x hx
  have hv := markov_homogeneous hMarkov hε hvdeg hvnorm x hx
  rw [hsplit,derivative_add,eval_add]
  exact (norm_add_le _ _).trans (add_le_add hu hv)

/-- A fixed exponential coefficient estimate on all positive Chebyshev
degrees suffices for a strict uniform asymptotic improvement over n². -/
theorem eventual_markov_gap_from_coefficients (hMarkov : ClassicalMarkov)
    (hCheb : ∀ j, Bounded (cheb j)) {a q ell : ℝ}
    (ha0 : 0<a) (ha1 : a<1) (hq0 : 0<q) (hq1 : q<1) (hell : 0<ell) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (p : ℂ[X]) (coeff : ℕ→ℂ), Bounded p →
      p=∑j∈range (n+1), Polynomial.C (coeff j)*cheb j →
      (∀ j:ℕ, 1≤j → j≤n → ‖coeff j‖≤2*a^(-((n-j:ℕ):ℝ))*q^⌊ell*(n:ℝ)⌋₊) →
      ∀ x:ℝ,x∈Set.Icc (-1) 1 → ‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2 := by
  obtain ⟨η,ρ,C,hη0,hη1,hρ0,hρ1,hC,hbound⟩ :=
    coefficient_exponential_tail ha0 ha1 hq0 hq1 hell
  let d : ℝ := (1-η)^2
  have hd0 : 0≤d := sq_nonneg _
  have hd1 : d<1 := by
    dsimp [d]
    nlinarith [mul_pos (show 0<η by exact hη0) (show 0<2-η by linarith)]
  let ε : ℝ := (1-d)/(4*(d+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  let c : ℝ := (1+d)/2
  have hc0 : 0<c := by dsimp [c]; positivity
  have hc1 : c<1 := by dsimp [c]; linarith
  have heq : ε*(d+1)=(1-d)/4 := by
    unfold ε
    have hd' : d+1≠0 := by positivity
    field_simp
  have hineq : d*(1+ε)+ε≤c := by
    dsimp [c]
    nlinarith
  refine ⟨c,hc0,hc1,?_⟩
  have hlim := tailMass_tendsto_zero hρ0.le hρ1 C
  have hmass : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*C*ρ^n≤ε :=
    ((tendsto_order.1 hlim).2 ε hε).mono (fun n hn=>hn.le)
  filter_upwards [hmass] with n hn
  intro p coeff hb hp hcoeff x hx
  let m := ⌊(1-η)*(n:ℝ)⌋₊
  have hm : (m:ℝ)≤(1-η)*(n:ℝ) := Nat.floor_le (by positivity)
  have hsq : (m:ℝ)^2≤d*(n:ℝ)^2 := by
    have hnon : 0≤(m:ℝ) := by positivity
    have hnon' : 0≤(1-η)*(n:ℝ) := by positivity
    dsimp [d]
    nlinarith [sq_nonneg ((m:ℝ)-((1-η)*(n:ℝ))),
      mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hnon hnon')]
  have hsmall : ∀ j≤n,m<j → ‖coeff j‖≤C*ρ^n := by
    intro j hj hjm
    exact (hcoeff j (by omega) hj).trans (hbound n j hj hjm)
  have hεmass : ((n:ℝ)+1)*(C*ρ^n)≤ε := by
    rwa [← mul_assoc]
  have ht := finite_truncation hMarkov hCheb coeff hp hb (by positivity : 0≤C*ρ^n)
    hε hsmall hεmass x hx
  calc
    _ ≤ _ := ht
    _ ≤ (d*(n:ℝ)^2)*(1+ε)+(n:ℝ)^2*ε := by gcongr
    _ = (d*(1+ε)+ε)*(n:ℝ)^2 := by ring
    _ ≤ c*(n:ℝ)^2 := mul_le_mul_of_nonneg_right hineq (sq_nonneg _)

end
end MarkovGap
