module

public import problems.erdos_0983.lean.phase.Limits
public import problems.erdos_0983.lean.phase.Power
@[expose] public section

namespace Erdos983Intermediate.Phase
open Filter Real
open scoped Topology

/-- Logarithmic excess variable, using the exact natural prime-count subtraction. -/
noncomputable def S (k : ℕ→ℕ) (n : ℕ) : ℝ :=
  log ((n:ℝ)/(excess n (k n):ℝ))

theorem excess_exp_eq_eventual (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n) :
    ∀ᶠ n : ℕ in atTop, (excess n (k n):ℝ)=(n:ℝ)*exp (-S k n) := by
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n hk' hn
  have ht := excess_pos hk'
  have htR : (0:ℝ)<excess n (k n) := by exact_mod_cast ht
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  unfold S
  rw [Real.exp_neg,Real.exp_log (div_pos hnR htR)]
  field_simp [hnR.ne']

theorem two_sided_implies_upper (hm : Param.PublishedTwoSidedMertens) :
    PublishedMertensUpper := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (h n hn).2

/-- A sharp further asymptotic for the intermediate range of Erdős #983:
when the excess has a super-polylogarithmic logarithmic deficit within the
stated scale, the two distinct lower mechanisms give the maximum of the
two sharp rates. Only the two-sided Mertens harmonic-prime estimate is
a published premise; the PNT is proved in Mathlib. -/
theorem erdos_983_superpolylog (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    (hk : ∀ᶠ n in atTop, n.primeCounting < k n ∧ k n≤n)
    (hSL : Tendsto (fun n => S k n/L n) atTop atTop)
    (hS2 : Tendsto (fun n => (S k n)^2/(log (S k n)*log n)) atTop (𝓝 0)) :
    Tendsto (fun n => (f (k n) n:ℝ) / F (S k n) (L n)) atTop (𝓝 1) := by
  have hk' := hk.mono (fun _ h => h.1)
  have htEq := excess_exp_eq_eventual k hk'
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let e := min ((1-l)/2) (1/8)
    have he : 0<e := lt_min (by linarith) (by norm_num)
    have he' : e<1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hle : l<1-e := by
      have H : e≤(1-l)/2 := min_le_left _ _
      linarith
    exact (phase_lower_eventual (S k) k e he he' hSL hS2 hk' htEq hmert).mono
      (fun _ H => hle.trans_le H)
  · intro u hu
    let e := min ((u-1)/2) (1/2)
    have he : 0<e := lt_min (by linarith) (by norm_num)
    have he' : e<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have heu : 1+e<u := by
      have H : e≤(u-1)/2 := min_le_left _ _
      linarith
    exact (phase_upper_eventual (S k) k e he he' hSL hS2 hk' htEq (two_sided_implies_upper hmert)).mono
      (fun _ H => H.trans_lt heu)

/-- The two asymptotic mechanisms meet when the logarithmic excess scale
has exponent 4/3. Both constants are sharp across the fixed-power regimes. -/
theorem erdos_983_phase_power (hmert : Param.PublishedTwoSidedMertens) (k : ℕ→ℕ)
    (A : ℝ) (hA : 1<A)
    (hk : ∀ᶠ n in atTop, n.primeCounting<k n ∧ k n≤n)
    (hS : Tendsto (fun n => S k n/(L n)^A) atTop (𝓝 1)) :
    Tendsto (fun n => (f (k n) n:ℝ)*log (L n)/(L n)^A) atTop
      (𝓝 (max (1/(A-1)) (4/A))) := by
  obtain ⟨hSL,hS2⟩ := Param.phase_power_window hA hS
  have H := erdos_983_superpolylog hmert k hk hSL hS2
  have H' := Param.phase_power_scale hA hS
  have hp := Param.phaseScale_atTop hSL
  have J := H.mul H'
  rw [one_mul] at J
  apply J.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with n hn
  change (f (k n) n:ℝ)/F (S k n) (L n) *
    (F (S k n) (L n)*log (L n)/(L n)^A) =
    (f (k n) n:ℝ)*log (L n)/(L n)^A
  have hn' : 0<F (S k n) (L n) := hn
  calc
    _ = (((f (k n) n:ℝ)/F (S k n) (L n))*F (S k n) (L n))*log (L n)/(L n)^A := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']


end Erdos983Intermediate.Phase
