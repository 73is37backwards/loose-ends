module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Set
namespace DistanceVariance.ProjectedKernel

/-- The angular mean of the three-dimensional Euclidean distance, in radii. -/
def mean3 (s a : ℝ) : ℝ := if a ≤ s then s+a^2/(3*s) else a+s^2/(3*a)

/-- The exact cubic correction from the tangent at the origin. -/
theorem cubic_correction {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    mean3 s a = s + a^2/(3*s) - (max (a-s) 0)^3/(3*s*a) := by
  by_cases h : a ≤ s
  · simp [mean3,h]
  · simp only [mean3,ite_eq_right h,max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    field_simp; ring

private lemma tang_in {s a : ℝ} (hs : 0 < s) (_ha : 0 ≤ a) :
    mean3 s a ≤ s+a^2/(3*s) := by
  by_cases h : a ≤ s
  · simp [mean3,h]
  · have hpos : 0 < a := hs.trans (lt_of_not_ge h)
    rw [cubic_correction hs hpos]; exact sub_le_self _ (by positivity)

private def slopeOut (s x : ℝ) := (3*x^2-s^2)/(6*x^3)

private lemma tang_out {s x a : ℝ} (hs : 0 < s) (hsx : s < x) (ha : 0 ≤ a) :
    mean3 s a ≤ (x+s^2/(3*x))+slopeOut s x*(a^2-x^2) := by
  have hx := lt_trans hs hsx
  have hxsq := sq_le_sq' (by linarith : -x ≤ s) hsx.le
  have hcore : 0 ≤ s*(3*x^2-s^2)-2*s^2*x := by
    have H := mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hsx.le)) (by linarith : 0 ≤ 3*x+s)
    nlinarith only [H]
  by_cases has : a ≤ s
  · rw [mean3,ite_eq_left has]
    unfold slopeOut
    have hsq := sq_le_sq' (by linarith : -s ≤ a) has
    have hcoeff : 0 ≤ -a^2*s-2*a^2*x+3*s*x^2 := by
      nlinarith only [hcore,mul_nonneg (sub_nonneg.mpr hsq) (by linarith : 0 ≤ s+2*x)]
    have H := mul_nonneg (sq_nonneg (x-s)) hcoeff
    apply (mul_le_mul_iff_of_pos_right (show 0 < 6*x^3*s by positivity)).mp
    field_simp
    nlinarith only [H]
  · rw [mean3,ite_eq_right has]
    unfold slopeOut
    have hsa := le_of_not_ge has
    have hap := hs.trans_le hsa
    have hcoeff : 0 ≤ -a*s^2+3*a*x^2-2*s^2*x := by
      nlinarith only [hcore,mul_nonneg (sub_nonneg.mpr hsa) (by nlinarith [sq_nonneg s] : 0 ≤ 3*x^2-s^2)]
    have H := mul_nonneg (sq_nonneg (x-a)) hcoeff
    apply (mul_le_mul_iff_of_pos_right (show 0 < 6*x^3*a by positivity)).mp
    field_simp
    nlinarith only [H]

/-- The true 3D angular formula is concave in the squared first radius. The proof uses
exact supporting affine functions, so no regularity of singular kernels is presupposed. -/
theorem squared_radius_concave {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (Ici 0) (fun t => mean3 s (Real.sqrt t)) := by
  obtain rfl|hs := eq_or_lt_of_le hs
  · have h : (fun t => mean3 0 (Real.sqrt t)) = Real.sqrt := by
      ext t
      by_cases h : Real.sqrt t ≤ 0
      · have : Real.sqrt t = 0 := le_antisymm h (Real.sqrt_nonneg _)
        simp [mean3,this]
      · simp [mean3,h]
    rw [h]; exact Real.strictConcaveOn_sqrt.concaveOn
  have support (u : ℝ) (hu : 0 ≤ u) : ∃ k : ℝ, ∀ t, 0 ≤ t →
      mean3 s (Real.sqrt t) ≤ mean3 s (Real.sqrt u) + k*(t-u) := by
    by_cases h : Real.sqrt u ≤ s
    · refine ⟨1/(3*s),?_⟩
      intro t ht
      have H := tang_in hs (Real.sqrt_nonneg t)
      rw [Real.sq_sqrt ht] at H
      rw [show mean3 s (Real.sqrt u)=s+u/(3*s) by simp [mean3,h,Real.sq_sqrt hu]]
      convert H using 1; ring
    · refine ⟨slopeOut s (Real.sqrt u),?_⟩
      intro t ht
      rw [show mean3 s (Real.sqrt u)=(Real.sqrt u+s^2/(3*Real.sqrt u)) by simp [mean3,h]]
      simpa only [Real.sq_sqrt ht,Real.sq_sqrt hu] using tang_out hs (lt_of_not_ge h) (Real.sqrt_nonneg t)
  exact ⟨convex_Ici _, by
    intro x hx y hy a b ha hb hab
    change 0 ≤ x at hx; change 0 ≤ y at hy
    simp only [smul_eq_mul]
    obtain ⟨k,hk⟩ := support (a*x+b*y) (by positivity)
    have H := add_le_add (mul_le_mul_of_nonneg_left (hk x hx) ha) (mul_le_mul_of_nonneg_left (hk y hy) hb)
    nlinarith only [H, congrArg (fun z : ℝ => z*mean3 s (Real.sqrt (a*x+b*y))) hab,
      congrArg (fun z : ℝ => z*k*(a*x+b*y)) hab]⟩

private lemma tang_strict_right {s x a : ℝ} (hs : 0 < s) (hsx : s < x) (hxa : x < a) :
    mean3 s a < (x+s^2/(3*x))+slopeOut s x*(a^2-x^2) := by
  have hx := lt_trans hs hsx
  have hap := lt_trans hx hxa
  have hsa := lt_trans hsx hxa
  have hxsq := sq_lt_sq' (by linarith : -x < s) hsx
  have hcore : 0 < s*(3*x^2-s^2)-2*s^2*x := by
    have H := mul_pos (mul_pos hs (sub_pos.mpr hsx)) (by linarith : 0 < 3*x+s)
    nlinarith only [H]
  have hcoeff : 0 < -a*s^2+3*a*x^2-2*s^2*x := by
    nlinarith only [hcore,mul_nonneg (sub_nonneg.mpr hsa.le) (by nlinarith [sq_nonneg s] : 0 ≤ 3*x^2-s^2)]
  have H := mul_pos (sq_pos_of_pos (sub_pos.mpr hxa)) hcoeff
  rw [mean3,ite_eq_right hsa.not_ge]
  unfold slopeOut
  apply (mul_lt_mul_iff_of_pos_right (show 0 < 6*x^3*a by positivity)).mp
  field_simp
  nlinarith only [H]

/-- The angular mean satisfies a strict chord inequality whenever the interval actually
reaches past the transition radius; the initial endpoint may be zero. -/
theorem strict_chord {s x y a b : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hxy : x < y)
    (hsy : s^2 < y) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    a*mean3 s (Real.sqrt x)+b*mean3 s (Real.sqrt y) < mean3 s (Real.sqrt (a*x+b*y)) := by
  let u := a*x+b*y
  have hy : 0 < y := hx.trans_lt hxy
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huy : u < y := by dsimp [u]; nlinarith only [mul_pos ha (sub_pos.mpr hxy),congrArg (fun z : ℝ=>z*y) hab]
  have hsy' : s < Real.sqrt y := by nlinarith [Real.sqrt_nonneg y,Real.sq_sqrt hy.le]
  obtain rfl|hs := eq_or_lt_of_le hs
  · have H0 (t : ℝ) : mean3 0 (Real.sqrt t)=Real.sqrt t := by
      by_cases h : Real.sqrt t ≤ 0
      · have : Real.sqrt t=0 := le_antisymm h (Real.sqrt_nonneg _); simp [mean3,this]
      · simp [mean3,h]
    simp only [H0]
    exact Real.strictConcaveOn_sqrt.2 hx hy.le hxy.ne ha hb hab
  have supstrict : ∃ k : ℝ,
      mean3 s (Real.sqrt x) ≤ mean3 s (Real.sqrt u)+k*(x-u) ∧
      mean3 s (Real.sqrt y) < mean3 s (Real.sqrt u)+k*(y-u) := by
    by_cases h : Real.sqrt u ≤ s
    · refine ⟨1/(3*s),?_⟩
      rw [show mean3 s (Real.sqrt u) = s+u/(3*s) by simp [mean3,h,Real.sq_sqrt hu]]
      constructor
      · have H := tang_in hs (Real.sqrt_nonneg x); rw [Real.sq_sqrt hx] at H
        convert H using 1; ring
      · rw [cubic_correction hs (Real.sqrt_pos.mpr hy),Real.sq_sqrt hy.le]
        have hp : 0 < (max (Real.sqrt y - s) 0)^3/(3*s*Real.sqrt y) := by
          rw [max_eq_left (sub_nonneg.mpr hsy'.le)]; positivity
        convert sub_lt_self (s+y/(3*s)) hp using 1; ring
    · refine ⟨slopeOut s (Real.sqrt u),?_⟩
      rw [show mean3 s (Real.sqrt u) = Real.sqrt u+s^2/(3*Real.sqrt u) by simp [mean3,h]]
      constructor
      · simpa only [Real.sq_sqrt hx,Real.sq_sqrt hu] using tang_out hs (lt_of_not_ge h) (Real.sqrt_nonneg x)
      · simpa only [Real.sq_sqrt hy.le,Real.sq_sqrt hu] using tang_strict_right hs (lt_of_not_ge h) (Real.sqrt_lt_sqrt hu huy)
  obtain ⟨k,hx',hy'⟩ := supstrict
  have H := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx' ha.le) (mul_lt_mul_of_pos_left hy' hb)
  change _ < mean3 s (Real.sqrt u)
  nlinarith only [H, congrArg (fun z : ℝ => z*mean3 s (Real.sqrt u)) hab,
    congrArg (fun z : ℝ => z*k*u) hab, congrArg (fun z : ℝ => k*z) (show u = a*x+b*y from rfl)]

#print axioms cubic_correction
#print axioms squared_radius_concave
#print axioms strict_chord
end DistanceVariance.ProjectedKernel
