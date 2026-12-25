module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimTaylor
open Real Set

/-- Global Taylor remainder for the decaying exponential, no compact support assumption. -/
theorem exp_neg_second (x : ℝ) (hx : 0≤x) :
    0≤1-x+x^2/2-Real.exp (-x) ∧ 1-x+x^2/2-Real.exp (-x)≤x^3/6 := by
  let f : ℝ→ℝ := fun t => Real.exp (-t)-(1-t)
  have fder (t : ℝ) : HasDerivAt f (1-Real.exp (-t)) t := by
    have H := ((hasDerivAt_id t).neg.exp).sub ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    convert H using 1
    · rfl
    · change 1-Real.exp (-t)=Real.exp (-t)*(-1)-(0-1); ring
  have fm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by dsimp [f]; fun_prop)
      (fun t _ => (fder t).differentiableAt.differentiableWithinAt)
    intro t ht; rw [(fder t).deriv]
    have ht' : 0≤t := mem_Ici.mp (interior_subset ht)
    have h := Real.exp_le_exp.mpr (show -t≤0 by linarith)
    rw [Real.exp_zero] at h; linarith
  have f0 : f 0=0 := by simp [f]
  have fpos (t : ℝ) (ht : 0≤t) : 0≤f t := by rw [←f0]; exact fm (by simp) ht ht
  let g : ℝ→ℝ := fun t => 1-t+t^2/2-Real.exp (-t)
  have gder (t : ℝ) : HasDerivAt g (f t) t := by
    have H := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add (((hasDerivAt_id t).pow 2).div_const 2)).sub ((hasDerivAt_id t).neg.exp)
    convert H using 1
    · rfl
    · dsimp [f,id]; norm_num; ring
  have gm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by dsimp [g]; fun_prop)
      (fun t _ => (gder t).differentiableAt.differentiableWithinAt)
    intro t ht; rw [(gder t).deriv]; exact fpos t (mem_Ici.mp (interior_subset ht))
  have g0 : g 0=0 := by simp [g]
  have gpos (t : ℝ) (ht : 0≤t) : 0≤g t := by rw [←g0]; exact gm (by simp) ht ht
  let H : ℝ→ℝ := fun t => t^3/6-g t
  have Hder (t : ℝ) : HasDerivAt H (g t) t := by
    have hy := ((hasDerivAt_id t).pow 3).div_const (6:ℝ)
    convert hy.sub (gder t) using 1
    · rfl
    · change 1-t+t^2/2-Real.exp (-t)=3*t^2*1/6-(Real.exp (-t)-(1-t)); ring
  have Hm : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by dsimp [H,g]; fun_prop)
      (fun t _ => (Hder t).differentiableAt.differentiableWithinAt)
    intro t ht; rw [(Hder t).deriv]; exact gpos t (mem_Ici.mp (interior_subset ht))
  have H0 : H 0=0 := by simp [H,g0]
  have Hpos : 0≤H x := by rw [←H0]; exact Hm (by simp) hx hx
  exact ⟨gpos x hx,by dsimp [H,g] at Hpos; linarith⟩

/-- Global first-order remainder for the same decaying exponential. -/
theorem exp_neg_first (x : ℝ) (hx : 0≤x) :
    0≤Real.exp (-x)-(1-x) ∧ Real.exp (-x)-(1-x)≤x^2/2 := by
  have h := Real.add_one_le_exp (-x)
  have hs := (exp_neg_second x hx).1
  constructor <;> linarith

theorem exp_neg_zero (x : ℝ) (hx : 0≤x) : 0≤1-Real.exp (-x) ∧ 1-Real.exp (-x)≤x := by
  have h := Real.exp_le_exp.mpr (show -x≤0 by linarith)
  rw [Real.exp_zero] at h
  have := (exp_neg_first x hx).1
  constructor <;> linarith

/-- Uniform second-order approximation to sqrt(1-y) through y=1. -/
theorem sqrt_sub_one_remainder (y : ℝ) (hy : 0≤y) (hy1 : y≤1) :
    0≤1-y/2-y^2/8-Real.sqrt (1-y) ∧
    1-y/2-y^2/8-Real.sqrt (1-y) ≤ y^3/2 := by
  let s := Real.sqrt (1-y)
  let u := 1-y/2-y^2/8
  have hs : 0≤s := Real.sqrt_nonneg _
  have hss : s^2=1-y := Real.sq_sqrt (sub_nonneg.mpr hy1)
  have hy2 : y^2≤y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hu : 3/8≤u := by dsimp [u]; linarith
  have hy4 : y^4≤y^3 := by nlinarith [mul_nonneg (pow_nonneg hy 3) (sub_nonneg.mpr hy1)]
  have he : u^2-s^2=y^3/8+y^4/64 := by rw [hss]; dsimp [u]; ring
  have hUs : s≤u := by
    by_contra hn
    have := sq_lt_sq' (show -s<u by linarith) (lt_of_not_ge hn)
    nlinarith [pow_nonneg hy 3,pow_nonneg hy 4]
  have hUsBound : u-s≤3*y^3/8 := by
    have hh := mul_le_mul_of_nonneg_left (show 3/8≤u+s by linarith) (sub_nonneg.mpr hUs)
    nlinarith
  exact ⟨sub_nonneg.mpr hUs,hUsBound.trans (by nlinarith [pow_nonneg hy 3])⟩

/-- For nonnegative t,u and h, the mean-distance radial prefactor is bounded by an
explicit cubic remainder, uniform for arbitrarily large t,u. -/
theorem radial_pair_second (t u h : ℝ) (ht : 0≤t) (hu : 0≤u) (hh : 0≤h) :
    let A := (t+u)/2
    let B := (3*t^2+3*u^2-2*t*u)/8
    let F := Real.sqrt ((Real.exp (-2*t*h)+Real.exp (-2*u*h))/2)
    |F-(1-A*h+B*h^2)|≤4*(t+u)^3*h^3 := by
  let x := 2*t*h
  let z := 2*u*h
  let y := 1-(Real.exp (-x)+Real.exp (-z))/2
  have hx : 0≤x := by dsimp [x]; positivity
  have hz : 0≤z := by dsimp [z]; positivity
  obtain ⟨h0x,h1x⟩ := exp_neg_zero x hx
  obtain ⟨h0z,h1z⟩ := exp_neg_zero z hz
  obtain ⟨h2x,h3x⟩ := exp_neg_first x hx
  obtain ⟨h2z,h3z⟩ := exp_neg_first z hz
  obtain ⟨h4x,h5x⟩ := exp_neg_second x hx
  obtain ⟨h4z,h5z⟩ := exp_neg_second z hz
  have hy : 0≤y := by dsimp [y]; linarith
  have hy1 : y≤1 := by dsimp [y]; linarith [Real.exp_pos (-x),Real.exp_pos (-z)]
  let m := (x+z)/2
  let s := (x^2+z^2)/4
  have hm : 0≤m := by dsimp [m]; positivity
  have hs : 0≤s := by dsimp [s]; positivity
  have hmy : y≤m := by dsimp [y,m]; linarith
  have hsmy : m-y≤s := by dsimp [y,m,s]; linarith
  have he : 0≤y-m+s ∧ y-m+s≤(x^3+z^3)/12 := by
    dsimp [y,m,s]; constructor <;> linarith
  have hyy : 0≤m^2-y^2 ∧ m^2-y^2≤2*m*s := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hmy) (show 0≤m+y by linarith)]
    · have h := mul_le_mul hsmy (show m+y≤2*m by linarith) (show 0≤m+y by linarith) hs
      nlinarith
  have hYcube : y^3≤m^3 := by gcongr
  obtain ⟨hq0,hq1⟩ := sqrt_sub_one_remainder y hy hy1
  have hrL : -(m^3/2+(x^3+z^3)/24)≤Real.sqrt (1-y)-(1-m/2+s/2-m^2/8) := by linarith [he.2,hyy.1]
  have hrU : Real.sqrt (1-y)-(1-m/2+s/2-m^2/8)≤m*s/4 := by linarith [he.1,hyy.2]
  have hR : |Real.sqrt (1-y)-(1-m/2+s/2-m^2/8)|≤4*(t+u)^3*h^3 := by
    apply abs_le.mpr
    constructor
    · have hc : m^3/2+(x^3+z^3)/24≤4*(t+u)^3*h^3 := by
        dsimp [m,x,z]
        nlinarith [mul_nonneg (mul_nonneg ht hu) (pow_nonneg hh 3),
          mul_nonneg (mul_nonneg (sq_nonneg t) hu) (pow_nonneg hh 3),
          mul_nonneg (mul_nonneg ht (sq_nonneg u)) (pow_nonneg hh 3),
          mul_nonneg (pow_nonneg ht 3) (pow_nonneg hh 3),
          mul_nonneg (pow_nonneg hu 3) (pow_nonneg hh 3)]
      linarith
    · have hc : m*s/4≤4*(t+u)^3*h^3 := by
        dsimp [m,s,x,z]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) hu) (pow_nonneg hh 3),
          mul_nonneg (mul_nonneg ht (sq_nonneg u)) (pow_nonneg hh 3),
          mul_nonneg (pow_nonneg ht 3) (pow_nonneg hh 3),
          mul_nonneg (pow_nonneg hu 3) (pow_nonneg hh 3)]
      linarith
  convert hR using 2
  · congr 1
    · dsimp [y,x,z]; ring_nf
    · dsimp [m,s,x,z]; ring

#print axioms exp_neg_second
#print axioms radial_pair_second
end DistanceVariance.HighDimTaylor
