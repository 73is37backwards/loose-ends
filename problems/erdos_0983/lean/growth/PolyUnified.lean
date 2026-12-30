module
public import problems.erdos_0983.lean.growth.PolySmooth
public import problems.erdos_0983.lean.growth.UnifiedFinite
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def polyLogScale (n:ℕ) (s:ℝ) : ℝ :=
  max (log (L n)) (max (log s) (X n*polyExponent (1-s/X n)))

theorem polyScale_eqv_zero {k φ:ℕ→ℕ} (hφ:StrictMono φ)
    (hS:Tendsto (fun i=>Phase.S k (φ i)) atTop atTop)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i=>polyLogScale (φ i) (Phase.S k (φ i))/logScaleAll (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  let δ := fun i=>Phase.S k (φ i)/X (φ i)
  have hX := X_tendsto.comp hφ.tendsto_atTop
  have hupper : Tendsto (fun i=>1/(1-2*δ i)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub (hSX.const_mul 2)
    have H1 : Tendsto (fun i=>1-2*δ i) atTop (𝓝 1) := by simpa [δ] using H
    simpa [one_div] using H1.inv₀ one_ne_zero
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hS.eventually_gt_atTop 1,hX.eventually_gt_atTop 0,hSX.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with i hs hx hd
    have hδ : 0<δ i := div_pos (by linarith) hx
    have H := polyExponent_small_lower hδ hd
    have H' : (Phase.S k (φ i))^2/X (φ i)/4≤X (φ i)*polyExponent (1-δ i) := by
      calc
        _ = X (φ i)*(δ i)^2/4 := by dsimp [δ]; field_simp [hx.ne']
        _ ≤ _ := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left H hx.le
    have hscale : 0<logScaleAll (φ i) (Phase.S k (φ i)) :=
      (log_pos hs).trans_le ((le_max_left _ _).trans (le_max_right _ _))
    apply hb.trans_le
    apply (le_div_iff₀ hscale).mpr
    rw [one_mul]
    unfold polyLogScale logScaleAll
    gcongr
  · intro b hb
    filter_upwards [hS.eventually_gt_atTop 1,hX.eventually_gt_atTop 0,hSX.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),hupper.eventually_lt_const hb] with i hs hx hd hu
    have hδ : 0<δ i := div_pos (by linarith) hx
    have H := polyExponent_small_upper hδ hd
    have hC : 1≤1/(1-2*δ i) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have H' : X (φ i)*polyExponent (1-δ i)≤(1/(1-2*δ i))*((Phase.S k (φ i))^2/X (φ i)/4) := by
      calc
        _ ≤ X (φ i)*((δ i)^2/(4*(1-2*δ i))) := mul_le_mul_of_nonneg_left H hx.le
        _ = _ := by dsimp [δ]; field_simp [hx.ne',(show 1-2*(Phase.S k (φ i)/X (φ i))≠0 by linarith)]
    have hscale : 0<logScaleAll (φ i) (Phase.S k (φ i)) :=
      (log_pos hs).trans_le ((le_max_left _ _).trans (le_max_right _ _))
    apply lt_of_le_of_lt _ hu
    apply (div_le_iff₀ hscale).mpr
    unfold polyLogScale
    apply max_le
    · have h : log (L (φ i))≤logScaleAll (φ i) (Phase.S k (φ i)) := le_max_left _ _
      exact h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hscale.le])
    · apply max_le
      · have h : log (Phase.S k (φ i))≤logScaleAll (φ i) (Phase.S k (φ i)) := (le_max_left _ _).trans (le_max_right _ _)
        exact h.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hC) hscale.le])
      · exact H'.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by linarith))

#print axioms polyScale_eqv_zero
end Erdos983Intermediate.Growth
