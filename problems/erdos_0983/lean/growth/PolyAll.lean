module
public import problems.erdos_0983.lean.growth.PolySubseq
public import problems.erdos_0983.lean.growth.PolyUnified
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem poly_positive_scale {k φ:ℕ→ℕ} (hφ:StrictMono φ) {δ:ℝ}
    (hd:0<δ) (hd2:δ<1/2)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 δ)) :
    Tendsto (fun i=>polyLogScale (φ i) (Phase.S k (φ i))/X (φ i)) atTop (𝓝 (polyExponent (1-δ))) := by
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
  have hp : Tendsto (fun i=>polyExponent (1-r i)) atTop (𝓝 (polyExponent (1-δ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have H := (Metric.tendsto_nhds.mp hSX) ε hε
    filter_upwards [H,hSX.eventually_lt_const hd2] with i h hi
    rw [Real.dist_eq] at h ⊢
    have J := polyExponent_lipschitz (show 1/2≤1-r i by dsimp [r]; linarith) (show 1/2≤1-δ by linarith)
    apply J.trans_lt
    rw [show 1-r i-(1-δ)= -(r i-δ) by ring,abs_neg]
    exact h
  have H := hlogL.max (hlogS.max hp)
  rw [max_eq_right (wideExponent_pos (by linarith : 1/2≤1-δ) (by linarith : 1-δ<1)).le,
      max_eq_right (wideExponent_pos (by linarith : 1/2≤1-δ) (by linarith : 1-δ<1)).le] at H
  apply H.congr'
  filter_upwards [hX.eventually_gt_atTop 0] with i hx
  change 0<X (φ i) at hx
  unfold polyLogScale
  rw [←max_div_div_right hx.le,←max_div_div_right hx.le]
  congr 2
  dsimp [r]
  field_simp [hx.ne']

theorem poly_full_subseq (ld:Param.PublishedLD) (hmert:Param.PublishedTwoSidedMertens)
    (k φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    {δ:ℝ} (hd:0≤δ) (hd2:δ<1/2)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 δ)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/polyLogScale (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  rcases hd.eq_or_lt with h|h
  · subst δ
    have hS := (Phase.sparse_S_top (hk.mono (fun _ h=>h.1)) hsmall).comp hφ.tendsto_atTop
    apply unified_common_ratio one_pos (poly_zero_subseq_old ld hmert k φ hφ hk hsmall hSX) (polyScale_eqv_zero hφ hS hSX)
    filter_upwards [hS.eventually_gt_atTop 1] with i hi
    exact ((log_pos hi).trans_le ((le_max_left _ _).trans (le_max_right _ _))).ne'
  · have hN := hφ.tendsto_atTop
    have hta : Tendsto (fun i=>log ((k (φ i)-(φ i).primeCounting:ℕ):ℝ)/X (φ i)) atTop (𝓝 (1-δ)) := by
      apply ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub hSX).congr'
      filter_upwards [hN.eventually hk,(X_tendsto.comp hN).eventually_gt_atTop 0,hN.eventually (eventually_gt_atTop (0:ℕ))] with i hi hx hn
      have hNpos : (0:ℝ)<φ i := by exact_mod_cast hn
      have htpos : (0:ℝ)<(k (φ i)-(φ i).primeCounting:ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hi.1)
      unfold Phase.S excess
      rw [Real.log_div hNpos.ne' htpos.ne']
      dsimp [X] at *
      field_simp [hx.ne']
      ring
    exact unified_common_ratio (wideExponent_pos (by linarith) (by linarith))
      (poly_positive_subseq hmert hφ (by linarith) (by linarith) (hN.eventually hk) hta)
      (poly_positive_scale hφ h hd2 hSX) ((X_tendsto.comp hN).eventually_gt_atTop 0 |>.mono (fun _ H=>H.ne'))

theorem erdos_983_unified_polynomial_logarithmic (ld:Param.PublishedLD)
    (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    {b:ℝ} (hb:b<1/2)
    (hbound:∀ᶠ n in atTop,Phase.S k n/X n≤b) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/polyLogScale n (Phase.S k n)) atTop (𝓝 1) := by
  let a := fun n=>Phase.S k n/X n
  have hS := Phase.sparse_S_top (hk.mono (fun _ H=>H.1)) hsmall
  have ha : ∀ᶠ n in atTop,a n∈Set.Icc 0 b := by
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,hbound] with n hs hx hn
    exact ⟨div_nonneg hs.le hx.le,hn⟩
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  obtain ⟨δ,hδ,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x:=a∘φ) (fun i=>(hφall i).2 : ∀ i,(a∘φ) i∈Set.Icc 0 b)
  have H' := poly_full_subseq ld hmert k (φ∘ψ) (hφ.comp hψ) hk hsmall hδ.1 (hδ.2.trans_lt hb) hlim
  obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
  exact (hφall (ψ i)).1 hi

#print axioms erdos_983_unified_polynomial_logarithmic
end Erdos983Intermediate.Growth
