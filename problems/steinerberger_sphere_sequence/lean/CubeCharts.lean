module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic

@[expose] public section


noncomputable section
set_option maxHeartbeats 1500000
open Set Metric WithLp
open scoped Real Topology ContDiff
namespace SphereSequence.CubeCharts

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := ℝ × ℝ

def square : Set P := Icc 0 1 ×ˢ Icc 0 1
def openSquare : Set P := Ioo 0 1 ×ˢ Ioo 0 1

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc
theorem square_convex : Convex ℝ square := (convex_Icc 0 1).prod (convex_Icc 0 1)

def θ (p : P) : ℝ := Real.pi / 3 * (p.1-1/2)
def t (p : P) : ℝ := Real.tan (θ p)
def u (p : P) : ℝ := Real.sqrt 2 * t p / Real.sqrt (1-t p^2)
def b (p : P) : ℝ := 2*p.2-1
def v (p : P) : ℝ := b p * Real.sqrt (1+u p^2) / Real.sqrt (2+u p^2-b p^2)
def L (p : P) : ℝ := Real.sqrt (1+u p^2+v p^2)
def baseChart (p : P) : E := WithLp.toLp 2 ![1/L p,u p/L p,v p/L p]

def chart (j : Fin 6) (p : P) : E :=
  let x := 1/L p
  let y := u p/L p
  let z := v p/L p
  if j=0 then WithLp.toLp 2 ![x,y,z]
  else if j=1 then WithLp.toLp 2 ![-x,y,z]
  else if j=2 then WithLp.toLp 2 ![y,x,z]
  else if j=3 then WithLp.toLp 2 ![y,-x,z]
  else if j=4 then WithLp.toLp 2 ![y,z,x]
  else WithLp.toLp 2 ![y,z,-x]

lemma theta_bounds {p : P} (hp : p∈square) : -(Real.pi/6) ≤ θ p ∧ θ p≤Real.pi/6 := by
  have h := hp.1
  change 0≤p.1 ∧ p.1≤1 at h
  unfold θ
  constructor <;> nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h.1, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h.2)]

lemma tan_bounds {p : P} (hp : p∈square) : |t p| ≤ 1/Real.sqrt 3 := by
  have ⟨hl,hu⟩:=theta_bounds hp
  have h₁ : -(Real.pi/6) ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by constructor <;> linarith [Real.pi_pos]
  have h₂ : θ p ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by constructor <;> linarith [Real.pi_pos]
  have h₃ : Real.pi/6 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by constructor <;> linarith [Real.pi_pos]
  have hlow := Real.strictMonoOn_tan.monotoneOn h₁ h₂ hl
  have hhi := Real.strictMonoOn_tan.monotoneOn h₂ h₃ hu
  rw [Real.tan_neg,Real.tan_pi_div_six] at hlow
  rw [Real.tan_pi_div_six] at hhi
  exact abs_le.mpr ⟨hlow,hhi⟩

lemma t_sq_le {p : P} (hp : p∈square) : t p^2≤1/3 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (tan_bounds hp) 2
  rw [sq_abs,div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at h
  exact h

lemma t_den_pos {p : P} (hp : p∈square) : 0<1-t p^2 := by linarith [t_sq_le hp]

lemma u_sq_eq {p : P} (hp : p∈square) : u p^2 = 2*t p^2/(1-t p^2) := by
  unfold u
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (t_den_pos hp).le]

lemma u_bound {p : P} (hp : p∈square) : |u p|≤1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,u_sq_eq hp,div_le_iff₀ (t_den_pos hp)]
  linarith [t_sq_le hp]

lemma b_bound {p : P} (hp : p∈square) : |b p|≤1 := by
  have h:=hp.2
  change 0≤p.2 ∧ p.2≤1 at h
  apply abs_le.mpr
  unfold b; constructor <;> linarith [h.1,h.2]

lemma v_den_pos {p : P} (hp : p∈square) : 0<2+u p^2-b p^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (b_bound hp) 2
  rw [sq_abs] at h
  nlinarith [sq_nonneg (u p)]

lemma v_sq_eq {p : P} (hp : p∈square) : v p^2 = b p^2*(1+u p^2)/(2+u p^2-b p^2) := by
  unfold v
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (v_den_pos hp).le]

lemma v_bound {p : P} (hp : p∈square) : |v p|≤1 := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) (b_bound hp) 2
  rw [sq_abs] at hb
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,v_sq_eq hp,div_le_iff₀ (v_den_pos hp)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (u p))]

lemma L_pos (p : P) : 0<L p := by unfold L; positivity
lemma L_sq (p : P) : L p^2=1+u p^2+v p^2 := Real.sq_sqrt (by positivity)

lemma chart_norm (j : Fin 6) (p : P) : ‖chart j p‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have H := L_sq p
  have hL : L p≠0 := (L_pos p).ne'
  fin_cases j <;> simp [chart,Matrix.cons_val_zero,div_pow] <;> field_simp [hL] <;> nlinarith

lemma smooth_theta (p : P) : ContDiffAt ℝ 2 θ p := by unfold θ; fun_prop
lemma smooth_t {p : P} (hp : p∈square) : ContDiffAt ℝ 2 t p := by
  have ⟨hl,hu⟩:=theta_bounds hp
  have hc : 0<Real.cos (θ p) := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  exact (Real.contDiffAt_tan.mpr hc.ne').comp p (smooth_theta p)

lemma smooth_u {p : P} (hp : p∈square) : ContDiffAt ℝ 2 u p := by
  have ht:=smooth_t hp
  have hh : ContDiffAt ℝ 2 (fun q=>1-t q^2) p := (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : P=> (1:ℝ)) p).sub (ht.pow 2)
  have hnum : ContDiffAt ℝ 2 (fun q=>Real.sqrt 2*t q) p := (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : P=>Real.sqrt 2) p).mul ht
  have hden : ContDiffAt ℝ 2 (fun q=>Real.sqrt (1-t q^2)) p := (Real.contDiffAt_sqrt (n:=2) (t_den_pos hp).ne').comp p hh
  unfold u
  exact hnum.div hden (Real.sqrt_pos.mpr (t_den_pos hp)).ne' 

lemma smooth_b (p : P) : ContDiffAt ℝ 2 b p := by unfold b; fun_prop
lemma smooth_v {p : P} (hp : p∈square) : ContDiffAt ℝ 2 v p := by
  have hu:=smooth_u hp
  have hb:=smooth_b p
  have hn : ContDiffAt ℝ 2 (fun q=>1+u q^2) p := (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : P=> (1:ℝ)) p).add (hu.pow 2)
  have hd : ContDiffAt ℝ 2 (fun q=>2+u q^2-b q^2) p := ((contDiffAt_const : ContDiffAt ℝ 2 (fun _ : P=> (2:ℝ)) p).add (hu.pow 2)).sub (hb.pow 2)
  have hn' : ContDiffAt ℝ 2 (fun q=>Real.sqrt (1+u q^2)) p := (Real.contDiffAt_sqrt (n:=2) (by positivity : 1+u p^2≠0)).comp p hn
  have hd' : ContDiffAt ℝ 2 (fun q=>Real.sqrt (2+u q^2-b q^2)) p := (Real.contDiffAt_sqrt (n:=2) (v_den_pos hp).ne').comp p hd
  unfold v
  exact (hb.mul hn').div hd' (Real.sqrt_pos.mpr (v_den_pos hp)).ne' 

lemma smooth_L {p : P} (hp : p∈square) : ContDiffAt ℝ 2 L p := by
  have hu:=smooth_u hp; have hv:=smooth_v hp
  have h : ContDiffAt ℝ 2 (fun q=>1+u q^2+v q^2) p := ((contDiffAt_const : ContDiffAt ℝ 2 (fun _ : P=> (1:ℝ)) p).add (hu.pow 2)).add (hv.pow 2)
  unfold L
  exact (Real.contDiffAt_sqrt (n:=2) (by positivity : 1+u p^2+v p^2≠0)).comp p h

theorem chart_smooth (j : Fin 6) {p : P} (hp : p∈square) : ContDiffAt ℝ 2 (chart j) p := by
  have hL:=smooth_L hp; have hu:=smooth_u hp; have hv:=smooth_v hp
  have hx : ContDiffAt ℝ 2 (fun q=>1/L q) p := contDiffAt_const.div hL (L_pos p).ne'
  have hy : ContDiffAt ℝ 2 (fun q=>u q/L q) p := hu.div hL (L_pos p).ne'
  have hz : ContDiffAt ℝ 2 (fun q=>v q/L q) p := hv.div hL (L_pos p).ne'
  apply contDiffAt_piLp' 2
  intro i
  fin_cases j <;> fin_cases i <;> simp [chart,Matrix.cons_val_zero] <;> first | simpa [one_div] using hx | simpa [one_div] using hx.neg | exact hy | exact hz


#print axioms chart_norm
#print axioms chart_smooth
end SphereSequence.CubeCharts
