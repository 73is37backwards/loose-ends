module

public import problems.oneill_spiro_diagonal.lean.arithmetic

/-! Normalising the crossing and incidence estimates. -/

@[expose] public section

namespace ConvexDiagonal

/-- Removal of density normalizations. This version accepts real casts of actual counts. -/
theorem finite_gap_counts
    (n e b a u i k r : ℝ)
    (hn : 10^12 ≤ n) (hu : 0 ≤ u) (he : 0 ≤ e)
    (low : n*(n-1)*(n-2)/6 ≤ (n-2)*e)
    (bad : b+n*(n-1)*(n-2)/6 ≤ (n-1)*e)
    (active : n*(n-1)*(n-2)/6 ≤ (a+n*(n/100+1))*n)
    (paths : a*u*n^2/160000 ≤ 2*n^3*b)
    (inactive : i ≤ n*(n/100+1)+u)
    (exceptional : n*k ≤ n^2+3*n*i+3*b)
    (repetition : r+n*(n-1)/2=3*e+i)
    (cover : e≤k+r) : (1/6+1/1000000000000)*n^2 < e := by
  have pos : 0 < n := by linarith
  have n2 : 0 < n-2 := by linarith
  have v := @finite_gap_arithmetic (1/n) (e/n^2) (b/n^3) (b/n^3) (a/n^2)
      (u/n^2) (i/n^2) (k/n^2) (r/n^2)
  have lower : n*(n-1)/6 ≤ e := by
    apply (le_of_mul_le_mul_right (a:=n-2) _ n2)
    nlinarith only [low]
  have paths' : a*u/160000 ≤ 2*n*b := by
    apply le_of_mul_le_mul_right (a:=n^2) _ (by positivity)
    nlinarith only [paths]
  apply (lt_div_iff₀ (by positivity : 0<n^2)).mp
  apply v
  · positivity
  · rw [div_le_div_iff₀ pos (by norm_num : (0:ℝ)<1000000000000)]
    linarith
  · positivity
  · field_simp; nlinarith only [lower]
  · field_simp; nlinarith only [bad]
  · rfl
  · field_simp; nlinarith only [active,he]
  · field_simp; nlinarith only [paths']
  · field_simp; nlinarith only [inactive]
  · field_simp; nlinarith only [exceptional]
  · field_simp; nlinarith only [repetition]
  · rw [←add_div]; exact div_le_div_of_nonneg_right cover (by positivity)

end ConvexDiagonal
