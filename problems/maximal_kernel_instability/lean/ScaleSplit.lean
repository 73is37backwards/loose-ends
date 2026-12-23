module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true

namespace KernelInstability

noncomputable def PosSup (f : ℝ → ℝ) : ℝ := sSup (f '' Set.Ioi (0 : ℝ))

theorem le_posSup (f : ℝ → ℝ) (U : ℝ) (hu : ∀ r > 0, f r ≤ U)
    (r : ℝ) (hr : 0 < r) : f r ≤ PosSup f := by
  apply le_csSup
  · exact ⟨U, by rintro x ⟨s, hs, rfl⟩; exact hu s hs⟩
  · exact ⟨r, hr, rfl⟩

theorem posSup_le (f : ℝ → ℝ) (U : ℝ) (hu : ∀ r > 0, f r ≤ U) :
    PosSup f ≤ U := by
  apply csSup_le
  · exact ⟨f 1, ⟨1, by norm_num, rfl⟩⟩
  · rintro x ⟨r, hr, rfl⟩
    exact hu r hr

theorem posSup_approx (f : ℝ → ℝ) (U : ℝ) (_hU : ∀ r > 0, f r ≤ U)
    (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, PosSup f - ε ≤ f r := by
  by_contra! h
  have hh : PosSup f ≤ PosSup f - ε := posSup_le f _ (fun r hr => (h r hr).le)
  linarith

def Mix (A B : ℝ → ℝ) (η S r : ℝ) :=
  (1-η) * A r + η * B (S*r)

/-- The supremum over all positive scales separates into two candidates as
  the ratio between the two kernels tends to infinity. The hypotheses are
  pointwise bounds and the elementary approximate-identity/tail limits. -/
theorem two_scale_sup_convergence
    (A B : ℝ → ℝ) (a0 UA UB η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hA : ∀ r > 0, A r ≤ UA)
    (hB : ∀ r > 0, B r ≤ UB)
    (hB0 : ∀ r > 0, 0 ≤ B r)
    (hsmall : ∀ δ > 0, ∃ t > 0, ∀ r > 0, r < t → |A r - a0| ≤ δ)
    (hlarge : ∀ δ > 0, ∃ t > 0, ∀ r, t < r → B r ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S0 > 0, ∀ S, S0 < S →
      |PosSup (Mix A B η S) -
        max ((1-η)*PosSup A) ((1-η)*a0 + η*PosSup B)| ≤ ε := by
  let L : ℝ := max ((1-η)*PosSup A) ((1-η)*a0 + η*PosSup B)
  have hc : 0 ≤ 1-η := by linarith
  obtain ⟨t, ht, htA⟩ := hsmall ε hε
  obtain ⟨u, hu, huB⟩ := hlarge ε hε
  obtain ⟨a, ha, haA⟩ := posSup_approx A UA hA ε hε
  obtain ⟨b, hb, hbB⟩ := posSup_approx B UB hB ε hε
  refine ⟨max 1 (max (u/t) (b/t)), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro S hS
  have hS0 : 0 < S := lt_trans (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hS
  have hSu : u/t < S :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hS
  have hSb : b/t < S :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hS
  have hbound : ∀ r > 0, Mix A B η S r ≤ (1-η)*UA + η*UB := by
    intro r hr
    unfold Mix
    exact add_le_add (mul_le_mul_of_nonneg_left (hA r hr) hc)
      (mul_le_mul_of_nonneg_left (hB (S*r) (mul_pos hS0 hr)) hη0)
  have hvA (r : ℝ) (hr : 0 < r) : A r ≤ PosSup A := le_posSup A UA hA r hr
  have hvB (r : ℝ) (hr : 0 < r) : B r ≤ PosSup B := le_posSup B UB hB r hr
  have heA : η*ε ≤ ε := by nlinarith
  have heB : (1-η)*ε ≤ ε := by nlinarith
  have hupper : PosSup (Mix A B η S) ≤ L + ε := by
    apply posSup_le
    intro r hr
    unfold Mix
    by_cases hrt : r < t
    · have hsmall' := (abs_le.mp (htA r hr hrt)).2
      have h1 := mul_le_mul_of_nonneg_left (show A r ≤ a0+ε by linarith) hc
      have h2 := mul_le_mul_of_nonneg_left (hvB (S*r) (mul_pos hS0 hr)) hη0
      have hL : (1-η)*a0+η*PosSup B ≤ L := le_max_right _ _
      nlinarith
    · have hur : u < S*r := lt_of_lt_of_le ((div_lt_iff₀ ht).mp hSu)
          (mul_le_mul_of_nonneg_left (le_of_not_gt hrt) hS0.le)
      have h1 := mul_le_mul_of_nonneg_left (hvA r hr) hc
      have h2 := mul_le_mul_of_nonneg_left (huB (S*r) hur) hη0
      have hL : (1-η)*PosSup A ≤ L := le_max_left _ _
      linarith
  have hlA : (1-η)*PosSup A - ε ≤ PosSup (Mix A B η S) := by
    have hh := le_posSup (Mix A B η S) _ hbound a ha
    change (1-η)*A a + η*B (S*a) ≤ PosSup (Mix A B η S) at hh
    have h1 := mul_le_mul_of_nonneg_left haA hc
    have h2 := mul_nonneg hη0 (hB0 (S*a) (mul_pos hS0 ha))
    nlinarith
  have hlB : (1-η)*a0 + η*PosSup B - ε ≤ PosSup (Mix A B η S) := by
    have hbb : 0 < b/S := div_pos hb hS0
    have hbt : b/S < t := by
      apply (div_lt_iff₀ hS0).mpr
      have h := (div_lt_iff₀ ht).mp hSb
      simpa [mul_comm] using h
    have hh := le_posSup (Mix A B η S) _ hbound (b/S) hbb
    change (1-η)*A (b/S) + η*B (S*(b/S)) ≤ PosSup (Mix A B η S) at hh
    have hmul : S * (b/S) = b := by field_simp
    rw [hmul] at hh
    have hsmall' := (abs_le.mp (htA (b/S) hbb hbt)).1
    have h1 := mul_le_mul_of_nonneg_left (show a0-ε ≤ A (b/S) by linarith) hc
    have h2 := mul_le_mul_of_nonneg_left hbB hη0
    nlinarith
  have hlower : L - ε ≤ PosSup (Mix A B η S) := by
    have hm : L ≤ PosSup (Mix A B η S) + ε := max_le (by linarith) (by linarith)
    linarith
  apply abs_le.mpr
  constructor <;> linarith


end KernelInstability
