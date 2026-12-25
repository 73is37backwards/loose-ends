module

public import problems.steinerberger_sphere_sequence.lean.CubeCharts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Set Metric WithLp
open scoped Real Topology ContDiff
namespace SphereSequence.CubeCharts

/-- The two triangular distribution functions on a radial cube patch. -/
def U (x : ℝ) : ℝ := 1/2+3/Real.pi * Real.arctan (x/Real.sqrt (2+x^2))
def V (x y : ℝ) : ℝ := 1/2+Real.sqrt (2+x^2)*y/(2*Real.sqrt (1+x^2+y^2))
def uv (p : P) : P := (u p,v p)
def UV (q : P) : P := (U q.1,V q.1 q.2)
def rawSquare : Set P := Icc (-1) 1 ×ˢ Icc (-1) 1

lemma uv_mem_raw {p : P} (hp : p∈square) : uv p∈rawSquare :=
  ⟨abs_le.mp (u_bound hp),abs_le.mp (v_bound hp)⟩

lemma u_den_sqrt {p : P} (hp : p∈square) :
    Real.sqrt (2+u p^2) = Real.sqrt 2 / Real.sqrt (1-t p^2) := by
  have hd:=t_den_pos hp
  rw [← Real.sqrt_div (by norm_num : (0:ℝ)≤2)]
  congr 1
  rw [u_sq_eq hp]
  field_simp [hd.ne']
  <;> ring

lemma U_inverse {p : P} (hp : p∈square) : U (u p)=p.1 := by
  have hd:=t_den_pos hp
  have hsd := (Real.sqrt_pos.mpr hd).ne'
  have hs2 : Real.sqrt 2≠0 := by positivity
  have hratio : u p / Real.sqrt (2+u p^2) = t p := by
    rw [u_den_sqrt hp]
    unfold u
    field_simp [hsd,hs2]
  have ⟨hl,hu⟩:=theta_bounds hp
  have ht := Real.arctan_tan (show -(Real.pi/2)<θ p by linarith [Real.pi_pos])
    (show θ p<Real.pi/2 by linarith [Real.pi_pos])
  unfold U
  rw [hratio,show t p=Real.tan (θ p) from rfl,ht]
  unfold θ
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma v_L_sqrt {p : P} (hp : p∈square) :
    L p = Real.sqrt (1+u p^2) * Real.sqrt (2+u p^2) / Real.sqrt (2+u p^2-b p^2) := by
  have hd:=v_den_pos hp
  have hh : 1+u p^2+v p^2 = (1+u p^2)*(2+u p^2)/(2+u p^2-b p^2) := by
    rw [v_sq_eq hp]
    field_simp [hd.ne']
    <;> ring
  unfold L
  rw [hh,Real.sqrt_div (by positivity : 0≤(1+u p^2)*(2+u p^2)),Real.sqrt_mul (by positivity : 0≤1+u p^2)]

lemma V_inverse {p : P} (hp : p∈square) : V (u p) (v p)=p.2 := by
  have hd := (Real.sqrt_pos.mpr (v_den_pos hp)).ne'
  have hu1 : Real.sqrt (1+u p^2)≠0 := by positivity
  have hu2 : Real.sqrt (2+u p^2)≠0 := by positivity
  unfold V
  change 1/2+Real.sqrt (2+u p^2)*v p/(2*L p)=p.2
  rw [v_L_sqrt hp]
  unfold v
  field_simp [hd,hu1,hu2]
  unfold b
  ring

theorem UV_leftInv {p : P} (hp : p∈square) : UV (uv p)=p := Prod.ext (U_inverse hp) (V_inverse hp)

lemma U_deriv (x : ℝ) : HasDerivAt U (3/(Real.pi*(1+x^2)*Real.sqrt (2+x^2))) x := by
  have hP : HasDerivAt (fun z:ℝ=>2+z^2) (2*x) x := by
    convert (hasDerivAt_pow 2 x).const_add (2:ℝ) using 1 <;> ring
  have hp : 0<2+x^2 := by positivity
  have hs := (Real.hasDerivAt_sqrt hp.ne').comp x hP
  have hq := (hasDerivAt_id x).div hs (Real.sqrt_pos.mpr hp).ne'
  have ha := (Real.hasDerivAt_arctan (x/Real.sqrt (2+x^2))).comp x hq
  have H := (ha.const_mul (3/Real.pi)).const_add (1/2)
  simp only [Function.comp_def,id_eq] at H
  unfold U
  convert H using 1
  · funext z; rfl
  · have hs2 := Real.sq_sqrt hp.le
    have hs0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [Real.pi_ne_zero,hs0,show 1+x^2≠0 by positivity]
    <;> nlinarith [mul_self_pos.mpr hs0, mul_self_pos.mpr (show 1+x^2≠0 by positivity)]

lemma V_deriv (x y : ℝ) : HasDerivAt (V x)
    (Real.sqrt (2+x^2)*(1+x^2)/(2*(Real.sqrt (1+x^2+y^2))^3)) y := by
  have hP : HasDerivAt (fun z:ℝ=>1+x^2+z^2) (2*y) y := by
    convert (hasDerivAt_pow 2 y).const_add (1+x^2) using 1 <;> ring
  have hp : 0<1+x^2+y^2 := by positivity
  have hs := (Real.hasDerivAt_sqrt hp.ne').comp y hP
  have hn := (hasDerivAt_id y).const_mul (Real.sqrt (2+x^2))
  have hd := hs.const_mul (2:ℝ)
  have hq := hn.div hd (mul_ne_zero (by norm_num : (2:ℝ)≠0) (Real.sqrt_pos.mpr hp).ne')
  have H := hq.const_add (1/2)
  simp only [Function.comp_def,id_eq] at H
  unfold V
  convert H using 1
  have hs2 := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hs0]
  <;> nlinarith [congrArg (fun z=>(Real.sqrt (2+x^2))*z) hs2]

lemma U_strictMono : StrictMono U := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(U_deriv x).deriv]
  positivity
lemma V_strictMono (x : ℝ) : StrictMono (V x) := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(V_deriv x y).deriv]
  positivity

lemma U_neg_one : U (-1)=0 := by
  unfold U
  have H : Real.arctan (1/Real.sqrt 3)=Real.pi/6 := by simp [one_div]
  rw [show 2+(-1:ℝ)^2=3 by norm_num,neg_div,Real.arctan_neg,H]
  field_simp [Real.pi_ne_zero]
  <;> ring
lemma U_one : U 1=1 := by
  unfold U
  norm_num [Real.arctan_inv_sqrt_three]
  field_simp [Real.pi_ne_zero]
  <;> ring

lemma V_neg_one (x : ℝ) : V x (-1)=0 := by
  unfold V
  have h : 1+x^2+(-1:ℝ)^2=2+x^2 := by ring
  rw [h]; field_simp [show Real.sqrt (2+x^2)≠0 by positivity]
  <;> ring
lemma V_one (x : ℝ) : V x 1=1 := by
  unfold V
  have h : 1+x^2+(1:ℝ)^2=2+x^2 := by ring
  rw [h]; field_simp [show Real.sqrt (2+x^2)≠0 by positivity]
  <;> ring

lemma UV_mem_square {q : P} (hq : q∈rawSquare) : UV q∈square := by
  change (U q.1∈Icc 0 1) ∧ (V q.1 q.2∈Icc 0 1)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [← U_neg_one]; exact U_strictMono.monotone hq.1.1
  · rw [← U_one]; exact U_strictMono.monotone hq.1.2
  · rw [← V_neg_one q.1]; exact (V_strictMono q.1).monotone hq.2.1
  · rw [← V_one q.1]; exact (V_strictMono q.1).monotone hq.2.2

theorem uv_rightInv {q : P} (hq : q∈rawSquare) : uv (UV q)=q := by
  have hp := UV_mem_square hq
  have hU := U_inverse hp
  have he : u (UV q)=q.1 := U_strictMono.injective hU
  have hV := V_inverse hp
  rw [he] at hV
  exact Prod.ext he ((V_strictMono q.1).injective hV)

theorem uv_inj : InjOn uv square := fun _p hp _q hq h=> (UV_leftInv hp).symm.trans ((congrArg UV h).trans (UV_leftInv hq))

lemma uv_strict {p : P} (hp : p∈openSquare) : |u p|<1 ∧ |v p|<1 := by
  have hp' : p∈square := ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  have h := U_inverse hp'
  have h' := V_inverse hp'
  constructor
  · apply abs_lt.mpr
    constructor
    · apply U_strictMono.lt_iff_lt.mp
      rw [U_neg_one,h]; exact hp.1.1
    · apply U_strictMono.lt_iff_lt.mp
      rw [U_one,h]; exact hp.1.2
  · apply abs_lt.mpr
    constructor
    · apply (V_strictMono (u p)).lt_iff_lt.mp
      rw [V_neg_one,h']; exact hp.2.1
    · apply (V_strictMono (u p)).lt_iff_lt.mp
      rw [V_one,h']; exact hp.2.2

#print axioms UV_leftInv
#print axioms uv_rightInv
#print axioms U_deriv
#print axioms V_deriv
end SphereSequence.CubeCharts
