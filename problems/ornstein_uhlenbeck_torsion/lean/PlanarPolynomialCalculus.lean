module
public import problems.ornstein_uhlenbeck_torsion.lean.PlanarPolynomialGeometry
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

private theorem cubic_deriv (a b c d z : ℝ) :
    HasDerivAt (fun v => a*v^3+b*v^2+c*v+d) (3*a*z^2+2*b*z+c) z := by
  have h := ((((hasDerivAt_id' z).fun_pow 3).const_mul a).add
    (((hasDerivAt_id' z).fun_pow 2).const_mul b)).add
      ((hasDerivAt_id' z).const_mul c)
  convert h.add (hasDerivAt_const z d) using 1
  norm_num
  ring

private theorem planarP_hasX (h x t : ℝ) :
    HasDerivAt (fun v => planarP h v t) (planarPx h) x := by
  convert cubic_deriv 0 0 (planarPx h) (planarP h 0 t) x using 1
  · ext v
    unfold planarP planarPx
    ring
  · ring

private theorem planarP_hasT (h x t : ℝ) :
    HasDerivAt (planarP h x) (planarPt h t) t := by
  convert cubic_deriv (-17*h^3/540) (h^2/9) (-h/6+h^3/80) (planarP h x 0) t using 1
  · ext v
    unfold planarP
    ring
  · unfold planarPt
    ring

private theorem planarPt_hasT (h t : ℝ) :
    HasDerivAt (planarPt h) (planarPtt h t) t := by
  convert cubic_deriv 0 (-17*h^3/180) (2*h^2/9) (-h/6+h^3/80) t using 1
  · ext v
    unfold planarPt
    ring
  · unfold planarPtt
    ring

private theorem planarD_hasX (h x t : ℝ) :
    HasDerivAt (fun v => planarD h v t) (2*h*(1+h*x)) x := by
  convert cubic_deriv 0 (h^2) (2*h) (1-t^2) x using 1
  · ext v
    unfold planarD
    ring
  · ring

private theorem planarD_hasT (h x t : ℝ) :
    HasDerivAt (planarD h x) (-2*t) t := by
  convert cubic_deriv 0 (-1) 0 ((1+h*x)^2) t using 1
  · ext v
    unfold planarD
    ring
  · ring

private theorem planarU_hasX (h x t : ℝ) :
    HasDerivAt (fun v => planarU h v t) (planarUx h x t) x := by
  convert ((planarD_hasX h x t).fun_mul ((planarP_hasX h x t).fun_pow 2)).div_const 2 using 1
  · rfl
  · unfold planarUx
    norm_num
    ring

private theorem planarU_hasT (h x t : ℝ) :
    HasDerivAt (planarU h x) (planarUt h x t) t := by
  convert ((planarD_hasT h x t).fun_mul ((planarP_hasT h x t).fun_pow 2)).div_const 2 using 1
  · rfl
  · unfold planarUt
    norm_num
    ring

private theorem planarUx_hasX (h x t : ℝ) :
    HasDerivAt (fun v => planarUx h v t) (planarUxx h x t) x := by
  have ha := ((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id' x).const_mul h)).const_mul h
  have hb := (planarP_hasX h x t).fun_pow 2
  have hc := ((planarD_hasX h x t).fun_mul (planarP_hasX h x t)).mul_const (planarPx h)
  convert (ha.fun_mul hb).add hc using 1
  · ext v
    unfold planarUx
    simp
  · unfold planarUxx
    norm_num
    ring

private theorem planarUt_hasT (h x t : ℝ) :
    HasDerivAt (planarUt h x) (planarUtt h x t) t := by
  have ha := (hasDerivAt_id' t).const_mul (-1)
  have hb := (planarP_hasT h x t).fun_pow 2
  have hc := ((planarD_hasT h x t).fun_mul (planarP_hasT h x t)).fun_mul (planarPt_hasT h t)
  convert (ha.fun_mul hb).add hc using 1
  · ext v
    unfold planarUt
    simp
  · unfold planarUtt
    norm_num
    ring

def planarDx (f : PlanarPoint → ℝ) (p : PlanarPoint) : ℝ :=
  deriv (fun s => f (s,p.2)) p.1

def planarDy (f : PlanarPoint → ℝ) (p : PlanarPoint) : ℝ :=
  deriv (fun s => f (p.1,s)) p.2

/-- Minus the Ornstein--Uhlenbeck operator in ordinary Cartesian coordinates. -/
def planarOU (f : PlanarPoint → ℝ) (p : PlanarPoint) : ℝ :=
  -planarDx (planarDx f) p - planarDy (planarDy f) p +
    p.1*planarDx f p+p.2*planarDy f p

private theorem planarT_hasY (p : PlanarPoint) :
    HasDerivAt (fun s => planarT (p.1,s)) (1/planarH) p.2 := by
  convert ((hasDerivAt_id' p.2).add (hasDerivAt_const p.2 (1:ℝ))).div_const planarH using 1
  · rfl
  · simp

theorem planarW_Dx (p : PlanarPoint) :
    planarDx planarW p = planarH^2*planarUx planarH p.1 (planarT p) := by
  exact ((planarU_hasX planarH p.1 (planarT p)).const_mul (planarH^2)).deriv

theorem planarW_Dy (p : PlanarPoint) :
    planarDy planarW p = planarH*planarUt planarH p.1 (planarT p) := by
  have h := ((planarU_hasT planarH p.1 (planarT p)).comp p.2
    (planarT_hasY p)).const_mul (planarH^2)
  have hh : planarH^2*(planarUt planarH p.1 (planarT p)*(1/planarH)) =
      planarH*planarUt planarH p.1 (planarT p) := by
    field_simp [planarH_pos.ne']
  exact hh ▸ h.deriv

theorem planarW_Dxx (p : PlanarPoint) :
    planarDx (planarDx planarW) p = planarH^2*planarUxx planarH p.1 (planarT p) := by
  change deriv (fun s => planarDx planarW (s,p.2)) p.1 = _
  simp only [planarW_Dx]
  exact ((planarUx_hasX planarH p.1 (planarT p)).const_mul (planarH^2)).deriv

theorem planarW_Dyy (p : PlanarPoint) :
    planarDy (planarDy planarW) p = planarUtt planarH p.1 (planarT p) := by
  change deriv (fun s => planarDy planarW (p.1,s)) p.2 = _
  simp only [planarW_Dy]
  have h := ((planarUt_hasT planarH p.1 (planarT p)).comp p.2
    (planarT_hasY p)).const_mul planarH
  have hh : planarH*(planarUtt planarH p.1 (planarT p)*(1/planarH)) =
      planarUtt planarH p.1 (planarT p) := by
    field_simp [planarH_pos.ne']
  exact hh ▸ h.deriv

theorem planarW_OU (p : PlanarPoint) :
    planarOU planarW p - 1 = planarResidual planarH p.1 (planarT p) := by
  unfold planarOU planarResidual
  rw [planarW_Dxx,planarW_Dyy,planarW_Dx,planarW_Dy]
  have hy : p.2 = -1+planarH*planarT p := by
    unfold planarT
    field_simp [planarH_pos.ne']
    ring
  rw [hy]
  ring

theorem planarW_smooth : ContDiff ℝ 2 planarW := by
  unfold planarW planarU planarD planarP planarT
  fun_prop

theorem planarW_residual {p : PlanarPoint} (hp : p ∈ planarClosed) :
    |planarOU planarW p - 1| ≤ 210*planarH^4 := by
  rw [planarW_OU]
  obtain ⟨hx,ht,_⟩ := planarClosed_bounds hp
  exact planarResidual_bound planarH_pos.le (planarH_small.trans (by norm_num)) hx (ht.trans (by norm_num))

end OrnsteinUhlenbeckTorsion
