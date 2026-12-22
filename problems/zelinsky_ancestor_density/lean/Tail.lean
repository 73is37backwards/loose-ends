module

public import problems.zelinsky_ancestor_density.lean.Poisson

@[expose] public section

open Real Nat Finset
namespace ZelinskyAncestor
theorem wpm_two_tails {l H : ℝ} (hl : 0 < l) (hH : 0 < H) (hsmall : H ≤ l/2)
    (N : ℕ) (F : Finset ℕ) (hF : F⊆range N)
    (hout : ∀ e∈F, H ≤ |(e:ℝ)-l|) :
    ∑ e∈F, wpm l e ≤ 6*Real.exp (-(H^2/(4*l))) := by
  let L := F.filter (fun e:ℕ => (e:ℝ) ≤ l)
  let U := F.filter (fun e:ℕ => ¬(e:ℝ) ≤ l)
  let s := H/(2*l)
  have hs : 0 < s := by positivity
  have hs4 : s≤1/4 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hL : ∀ e∈L, H*s≤(-s)*((e:ℝ)-l) := by
    intro e he
    have hh := hout e (mem_filter.mp he).1
    rw [abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp he).2)] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh hs.le]
  have hU : ∀ e∈U, H*s ≤ s*((e:ℝ)-l) := by
    intro e he
    have hh := hout e (mem_filter.mp he).1
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mem_filter.mp he).2))] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh hs.le]
  have hl' := wpm_tail hl.le (show |(-s)|≤1/4 by rw [abs_neg,abs_of_pos hs]; exact hs4) N L
    ((filter_subset _ _).trans hF) hL
  have hu' := wpm_tail hl.le (show |s|≤1/4 by rwa [abs_of_pos hs]) N U
    ((filter_subset _ _).trans hF) hU
  have hh : l*s^2-H*s=-(H^2/(4*l)) := by
    dsimp [s]
    field_simp
    ring
  rw [neg_sq,hh] at hl'
  rw [hh] at hu'
  rw [←sum_filter_add_sum_filter_not F (fun e:ℕ => (e:ℝ) ≤ l) (wpm l)]
  change (∑ e∈L, wpm l e) + (∑ e∈U, wpm l e) ≤ _
  linarith
#print axioms wpm_two_tails
end ZelinskyAncestor
