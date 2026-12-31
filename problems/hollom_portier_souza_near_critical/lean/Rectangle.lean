module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
@[expose] public section

namespace RLONearCritical

/-- An explicit horizontal/vertical rectangle of radius-independent width.
The vertical size condition is expressed without square roots; it is
equivalent to |y| ≤ (1/1000)√δ for δ≥0. -/
theorem inward_rectangle (rx ry x y δ:ℝ)
    (hδ:0<δ) (hδmax:δ≤1/4)
    (hR:rx^2+ry^2≤1) (hRy:|ry|≤19/20)
    (hx:|x|≤1/1000) (hy:y^2≤(1/1000:ℝ)^2*δ) :
    (x+rx)^2+(y+ry)^2≤(1+δ)^2 ∨
      (x-rx)^2+(y-ry)^2≤(1+δ)^2 := by
  let z:=rx*x+ry*y
  have hxSq:x^2≤(1/1000:ℝ)^2 := by
    have H:=mul_le_mul hx hx (abs_nonneg x) (by norm_num:0≤(1/1000:ℝ))
    simpa only [←pow_two,sq_abs] using H
  have hxLin:x^2≤(1/1000:ℝ)*|x| := by
    have H:=mul_le_mul_of_nonneg_right hx (abs_nonneg x)
    simpa only [←pow_two,sq_abs] using H
  have hRySq:ry^2≤(19/20:ℝ)^2 := by
    have H:=mul_le_mul hRy hRy (abs_nonneg ry) (by norm_num:0≤(19/20:ℝ))
    simpa only [←pow_two,sq_abs] using H
  have hmain:rx^2+ry^2+x^2+y^2-2*|z|≤(1+δ)^2 := by
    by_cases hr:|rx|≤1/10
    · have hRxSq:rx^2≤(1/10:ℝ)^2 := by
        have H:=mul_le_mul hr hr (abs_nonneg rx) (by norm_num:0≤(1/10:ℝ))
        simpa only [←pow_two,sq_abs] using H
      nlinarith [hRxSq,hRySq,hxSq,hy,hδmax,hδ.le,sq_nonneg δ,abs_nonneg z]
    · by_cases hxy:2*|y|≤(1/10:ℝ)*|x|
      · have hRx:(1/10:ℝ)*|x|≤|rx| * |x| :=
          mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hr)) (abs_nonneg x)
        have hY:|ry| * |y|≤|y| := by
          calc
            _ ≤ 1*|y| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
            _ = _ := one_mul _
        have htri:|rx*x|≤|z|+|ry*y| := by
          calc
            |rx*x| = |z + (-(ry*y))| := by congr 1; unfold z; ring
            _ ≤ |z|+|-(ry*y)| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        rw [abs_mul,abs_mul] at htri
        have hdot:(1/20:ℝ)*|x|≤|z| := by linarith
        nlinarith [hR,hy,hδ.le,sq_nonneg δ,hxLin,hdot,abs_nonneg x]
      · have hxRel:|x|≤20*|y| := by linarith [not_le.mp hxy]
        have H:=mul_le_mul hxRel hxRel (abs_nonneg x) (by positivity:0≤20*|y|)
        have hxRelSq:x^2≤400*y^2 := by
          nlinarith [sq_abs x,sq_abs y,H]
        nlinarith [hR,hy,hxRelSq,hδ.le,sq_nonneg δ,abs_nonneg z]
  by_cases hz:0≤z
  · right
    rw [abs_of_nonneg hz] at hmain
    unfold z at hmain
    nlinarith
  · left
    rw [abs_of_neg (not_le.mp hz)] at hmain
    unfold z at hmain
    nlinarith

/-- Rational bound for the cubic, valid on the entire nonnegative axis. -/
theorem cubic_bound (s:ℝ) (hs:0≤s) : s-s^3≤2/5 := by
  by_cases h:s≤2/5
  · nlinarith [mul_nonneg hs (sq_nonneg s)]
  · have H:=mul_nonneg (sq_nonneg (s-3/5)) (by linarith:0≤s+6/5)
    nlinarith

/-- The vertical departure of a half-angle midpoint, with no numerical
trigonometric approximation. -/
theorem sin_half_departure (t:ℝ) (ht:0≤t) (htmax:t≤2*Real.pi) :
    Real.sin t-Real.sin (t/2)≤2/5 := by
  let s:=Real.sin (t/2)
  let c:=Real.cos (t/2)
  have hs:0≤s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc:s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  have hcos:2*c-1≤1-s^2 := by nlinarith [sq_nonneg (1-c)]
  have hprod:=mul_le_mul_of_nonneg_left hcos hs
  have hsin:Real.sin t=2*s*c := by
    change Real.sin t=2*Real.sin (t/2)*Real.cos (t/2)
    rw [←Real.sin_two_mul]
    congr 1
    ring
  change Real.sin t-s≤2/5
  rw [hsin]
  nlinarith [cubic_bound s hs]

#print axioms inward_rectangle
#print axioms cubic_bound
#print axioms sin_half_departure
end RLONearCritical
