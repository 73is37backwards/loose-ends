module
public import problems.erdos_0983.lean.growth.FullExponent
public import problems.erdos_0983.lean.growth.PolyAll
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def fullPolyLogScale (n:ℕ) (s:ℝ) : ℝ :=
  max (log (L n)) (max (log s) (X n*polyFullExponent (1-s/X n)))

theorem full_positive_scale {k φ:ℕ→ℕ} (hφ:StrictMono φ) {δ:ℝ}
    (hd:0<δ)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 δ)) :
    Tendsto (fun i=>fullPolyLogScale (φ i) (Phase.S k (φ i))/X (φ i)) atTop (𝓝 (polyFullExponent (1-δ))) := by
  let r := fun i=>Phase.S k (φ i)/X (φ i)
  have hX := X_tendsto.comp hφ.tendsto_atTop
  have hL := L_tendsto.comp hφ.tendsto_atTop
  have hLX := LX_zero.comp hφ.tendsto_atTop
  have hrlog := (Real.continuousAt_log hd.ne').tendsto.comp hSX
  have hlogL : Tendsto (fun i=>log (L (φ i))/X (φ i)) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hLX
    · filter_upwards [hL.eventually_gt_atTop 1,hX.eventually_gt_atTop 0] with i hl hx
      exact div_nonneg (Real.log_nonneg hl.le) hx.le
    · filter_upwards [hL.eventually_gt_atTop 0,hX.eventually_gt_atTop 0] with i hl hx
      change 0<L (φ i) at hl
      exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hl]) hx.le
  have hlogS : Tendsto (fun i=>log (Phase.S k (φ i))/X (φ i)) atTop (𝓝 0) := by
    have H := (hrlog.mul hX.inv_tendsto_atTop).add hLX
    simp only [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [hSX.eventually (lt_mem_nhds hd),hX.eventually_gt_atTop 0] with i hr hx
    change 0<X (φ i) at hx
    have hs : 0<Phase.S k (φ i) := (div_pos_iff.mp hr).resolve_right (fun h=>not_lt_of_ge hx.le h.2) |>.1
    change log (Phase.S k (φ i)/X (φ i))*(X (φ i))⁻¹ + L (φ i)/X (φ i)=_
    rw [Real.log_div hs.ne' hx.ne']
    unfold L
    ring
  have hα : Tendsto (fun i=>1-r i) atTop (𝓝 (1-δ)) := tendsto_const_nhds.sub hSX
  have hp : Tendsto (fun i=>polyFullExponent (1-r i)) atTop (𝓝 (polyFullExponent (1-δ))) :=
    polyFullExponent_continuous.continuousAt.tendsto.comp hα
  have hPos := polyFullExponent_pos (a:=1-δ) (by linarith)
  have H := hlogL.max (hlogS.max hp)
  rw [max_eq_right hPos.le,max_eq_right hPos.le] at H
  apply H.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with i hx
  change 0<X (φ i) at hx
  unfold fullPolyLogScale
  rw [←max_div_div_right hx.le,←max_div_div_right hx.le]
  congr 2
  dsimp [r]
  field_simp [hx.ne']

/-- At the near-linear excess endpoint the new scale agrees identically
with the previously verified logarithmic profile on every sufficiently
late term of the subsequence. -/
theorem full_scale_eqv_zero {k φ:ℕ→ℕ} (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,fullPolyLogScale (φ i) (Phase.S k (φ i))=polyLogScale (φ i) (Phase.S k (φ i)) := by
  filter_upwards [hSX.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with i hi
  have h : 1/2≤1-Phase.S k (φ i)/X (φ i) := by linarith
  simp only [fullPolyLogScale,polyLogScale,polyFullExponent_high h]

#print axioms full_positive_scale
#print axioms full_scale_eqv_zero
end Erdos983Intermediate.Growth
