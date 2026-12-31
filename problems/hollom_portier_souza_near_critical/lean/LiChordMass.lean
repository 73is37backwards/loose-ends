module
public import problems.hollom_portier_souza_near_critical.lean.LiStadiumGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section

namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

/-- A fixed rational bound for π, derived from the tangent at π/16;
no decimal approximation or additional analytic premise is necessary. -/
theorem pi_le_sixteen_fifths : Real.pi≤16/5 := by
  have hπ:=Real.pi_pos
  have h2: (141/100:ℝ)≤Real.sqrt 2 := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by norm_num)
  let t:=Real.sqrt (2+Real.sqrt 2)
  have ht0:0≤t:=Real.sqrt_nonneg _
  have ht:t^2=2+Real.sqrt 2:=Real.sq_sqrt (by positivity)
  have htL:(24/13:ℝ)≤t := (sq_le_sq₀ (by norm_num) ht0).mp (by rw [ht]; linarith)
  have htU:t≤2 := (sq_le_sq₀ ht0 (by norm_num)).mp (by
    rw [ht]
    have h:Real.sqrt 2≤2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by norm_num)
    linarith)
  have hc:0<Real.cos (Real.pi/16):=Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hsn:0≤Real.sin (Real.pi/16):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs:Real.sin (Real.pi/16) ≤ (1/5:ℝ)*Real.cos (Real.pi/16) := by
    apply (sq_le_sq₀ hsn (by positivity)).mp
    rw [Real.sin_pi_div_sixteen,Real.cos_pi_div_sixteen]
    change (Real.sqrt (2-t)/2)^2≤((1/5)* (Real.sqrt (2+t)/2))^2
    have Hs:=Real.sq_sqrt (show 0≤2-t by linarith)
    have Hc:=Real.sq_sqrt (show 0≤2+t by linarith)
    nlinarith
  have Htan:Real.tan (Real.pi/16) ≤ 1/5 := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_le_iff₀ hc).mpr hs
  have Hangle:=Real.lt_tan (show 0<Real.pi/16 by linarith) (show Real.pi/16<Real.pi/2 by linarith)
  linarith

/-- The nonnegative horizontal chord cannot exceed its arc length. -/
theorem chordA_bounds (lo hi:ℝ)(hlo:0≤lo)(hle:lo≤hi)(hhi:hi≤Real.pi):
    0≤Real.cos lo-Real.cos hi ∧ Real.cos lo-Real.cos hi≤hi-lo := by
  have hp:0≤Real.cos lo-Real.cos hi:=sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hlo hhi hle)
  have H:=Real.abs_cos_sub_cos_le lo hi
  rw [abs_of_nonneg hp,abs_of_nonpos (sub_nonpos.mpr hle)] at H
  exact ⟨hp,by linarith⟩

/-- A minimum-arc pairing has Li's full geometric conditions once the
same-sign subfamily displacement inequality has been proved. -/
theorem li_conditions_from_arc_length {m:ℕ}(lo hi:Fin m→ℝ)
    (hrange:∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤Real.pi)
    (hLength:(∑ j:Fin m,(hi j-lo j))≤Real.pi/2)
    (hDis:LiDisplacement (chordA lo hi) (chordB lo hi)):
    LiConditions (chordA lo hi) (chordB lo hi) := by
  have hBounds (j:Fin m):0≤chordA lo hi j ∧ chordA lo hi j≤hi j-lo j :=
    chordA_bounds _ _ (hrange j).1 (hrange j).2.1 (hrange j).2.2
  apply li_conditions_of_displacement _ _ (fun j=>(hBounds j).1) _ hDis
  calc
    ∑ j,chordA lo hi j ≤ ∑ j:Fin m,(hi j-lo j) := sum_le_sum (fun j _=>(hBounds j).2)
    _ ≤ Real.pi/2 := hLength
    _ ≤ 8/5 := by linarith [pi_le_sixteen_fifths]

#print axioms pi_le_sixteen_fifths
#print axioms chordA_bounds
#print axioms li_conditions_from_arc_length
end
end RLONearCritical
