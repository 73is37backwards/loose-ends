module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.LimitStrict
public import Mathlib.Tactic

@[expose] public section
open Set
namespace Occupancy
noncomputable section

/-- A witness pair with a ratio within half a dyadic logarithmic unit of p
supplies a common interval of width 1/2 in the finite divisor core. -/
theorem witness_overlap (m p d e : ℕ) (hd:d∈m.divisors) (he:e∈m.divisors)
    (h:|Real.logb 2 (e:ℝ)-Real.logb 2 (d:ℝ)-Real.logb 2 (p:ℝ)| ≤ 1/2) :
    ∃ u:ℝ,Ico u (u+1/2) ⊆ cover 1 (divisorCenters m) ∩
        shift (cover 1 (divisorCenters m)) (Real.logb 2 p) := by
  let a:=Real.logb 2 (e:ℝ)
  let b:=Real.logb 2 (d:ℝ)+Real.logb 2 (p:ℝ)
  have h' : |a-b|≤1/2 := by simpa [a,b,sub_add_eq_sub_sub] using h
  obtain ⟨hl,hu⟩:=abs_le.mp h'
  refine ⟨max a b,?_⟩
  intro x hx
  have ha : a≤x := (le_max_left a b).trans hx.1
  have hb : b≤x := (le_max_right a b).trans hx.1
  have ha' : x<a+1 := by
    have H : max a b ≤ a+1/2 := max_le (by linarith) (by linarith)
    linarith [hx.2]
  have hb' : x<b+1 := by
    have H : max a b ≤ b+1/2 := max_le (by linarith) (by linarith)
    linarith [hx.2]
  refine ⟨cover_mem.mpr ⟨a,Finset.mem_image.mpr ⟨e,he,rfl⟩,ha,ha'⟩,?_⟩
  change x-Real.logb 2 p∈cover 1 (divisorCenters m)
  refine cover_mem.mpr ⟨Real.logb 2 d,Finset.mem_image.mpr ⟨d,hd,rfl⟩,?_,?_⟩
  · dsimp [b] at hb;linarith
  · dsimp [b] at hb';linarith

theorem log_ratio_to_dyadic (p d e:ℕ) (hd:0<d) (he:0<e)
    (h:|Real.log ((e:ℝ)/d)-Real.log (p:ℝ)|≤Real.log 2/4) :
    |Real.logb 2 (e:ℝ)-Real.logb 2 (d:ℝ)-Real.logb 2 (p:ℝ)| ≤ 1/2 := by
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have he0 : (e:ℝ)≠0 := by exact_mod_cast he.ne'
  rw [Real.log_div he0 hd0] at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  rw [←sub_div,←sub_div,abs_div,abs_of_pos hl]
  apply (div_le_iff₀ hl).mpr
  linarith

#print axioms witness_overlap
#print axioms log_ratio_to_dyadic
end
end Occupancy
