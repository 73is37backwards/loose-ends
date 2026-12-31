module
public import problems.erdos_0983.lean.growth.UnifiedScales
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem filler_HL_finite {Z:ℕ→ℝ} {a:ℝ}
    (hZL:Tendsto (fun n=>Z n/L n) atTop atTop)
    (hZX:Tendsto (fun n=>Z n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H Z n/L n) atTop (𝓝 a)) :
    Tendsto (fun n=>H (Phase.S (fillerK Z)) n/L n) atTop (𝓝 a) := by
  have hr := (filler_growth hZL hZX).2.2.2
  have J := (hr.pow 2).mul hHL
  norm_num at J
  apply J.congr'
  filter_upwards [(S_top_of_SL hZL).eventually_gt_atTop 0] with n hn
  unfold H
  field_simp [hn.ne']

theorem filler_HL_top {Z:ℕ→ℝ}
    (hZL:Tendsto (fun n=>Z n/L n) atTop atTop)
    (hZX:Tendsto (fun n=>Z n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H Z n/L n) atTop atTop) :
    Tendsto (fun n=>H (Phase.S (fillerK Z)) n/L n) atTop atTop := by
  have hr := (filler_growth hZL hZX).2.2.2
  apply ((hr.pow 2).pos_mul_atTop (by norm_num : (0:ℝ)<1^2) hHL).congr'
  filter_upwards [(S_top_of_SL hZL).eventually_gt_atTop 0] with n hn
  unfold H
  field_simp [hn.ne']

theorem unified_common_ratio {g d z:ℕ→ℝ} {c:ℝ} (hc:0<c)
    (hg:Tendsto (fun n=>g n/z n) atTop (𝓝 c))
    (hd:Tendsto (fun n=>d n/z n) atTop (𝓝 c))
    (hz:∀ᶠ n in atTop,z n≠0) : Tendsto (fun n=>g n/d n) atTop (𝓝 1) := by
  have H' := hg.div hd hc.ne'
  rw [div_self hc.ne'] at H'
  apply H'.congr'
  filter_upwards [hz] with n hn
  change g n/z n/(d n/z n)=g n/d n
  exact div_div_div_cancel_right₀ hn _ _

theorem unified_subcritical (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hHL:Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScale n (Phase.S k n)) atTop (𝓝 1) := by
  apply unified_common_ratio (c:=1) one_pos (subcritical_log_limit hmert k hk hSL hHL) (logScale_subcritical hSL hHL)
  filter_upwards [(S_top_of_SL hSL).eventually_gt_atTop 1] with n hn
  exact (Real.log_pos hn).ne'

theorem unified_critical (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ) {gamma:ℝ} (hg:0<gamma)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H (Phase.S k) n/L n) atTop (𝓝 gamma)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScale n (Phase.S k n)) atTop (𝓝 1) := by
  apply unified_common_ratio (show (0:ℝ)<max (1/2) (gamma/4) from (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _))
    (erdos_983_critical_exact hmert k hg hk hSX hHL) (logScale_critical hg hSL hHL)
  filter_upwards [L_tendsto.eventually_gt_atTop 0] with n hn
  exact hn.ne'

theorem unified_supercritical (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0))
    (hHL:Tendsto (fun n=>H (Phase.S k) n/L n) atTop atTop) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScale n (Phase.S k n)) atTop (𝓝 1) := by
  apply unified_common_ratio (by norm_num : (0:ℝ)<1/4) (erdos_983_supercritical_exact hmert k hk hSX hHL)
    (logScale_supercritical hSL hSX hHL)
  filter_upwards [(S_top_of_SL hSL).eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hs hx
  unfold H
  positivity

/-- On a subsequence in any finite critical-ratio range, fill the gaps by an
integer excess with the same limit and apply the full-sequence theorem. -/
theorem unified_finite_subseq (hmert:Param.PublishedTwoSidedMertens) (k φ:ℕ→ℕ) (hφ:StrictMono φ) {gamma:ℝ} (hg:0≤gamma)
    (hk:∀ᶠ i in atTop,(φ i).primeCounting<k (φ i) ∧ k (φ i)≤φ i)
    (hSL:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop atTop)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0))
    (hHL:Tendsto (fun i=>H (Phase.S k) (φ i)/L (φ i)) atTop (𝓝 gamma)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/logScale (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  obtain ⟨Z,hZL,hZX,hZHL⟩ : ∃ Z:ℕ→ℝ,
      Tendsto (fun n=>Z n/L n) atTop atTop ∧
      Tendsto (fun n=>Z n/X n) atTop (𝓝 0) ∧
      Tendsto (fun n=>H Z n/L n) atTop (𝓝 gamma) := by
    rcases hg.eq_or_lt with h|h
    · subst gamma; exact ⟨subcriticalZ,subcriticalZ_shape⟩
    · exact ⟨criticalZ gamma,criticalZ_shape h⟩
  obtain ⟨hk0,hSL0,hSX0,_⟩ := filler_growth hZL hZX
  have hHL0 := filler_HL_finite hZL hZX hZHL
  let k' := Phase.extendSeq φ k (fillerK Z)
  have hk' : ∀ᶠ n in atTop,n.primeCounting<k' n ∧ k' n≤n :=
    Phase.eventually_extendSeq (P:=fun n x=>n.primeCounting<x ∧ x≤n) hφ hk hk0
  have hSL' : Tendsto (fun n=>Phase.S k' n/L n) atTop atTop :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/L n) hφ hSL hSL0
  have hSX' : Tendsto (fun n=>Phase.S k' n/X n) atTop (𝓝 0) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/X n) hφ hSX hSX0
  have hHL' : Tendsto (fun n=>H (Phase.S k') n/L n) atTop (𝓝 gamma) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))^2/X n/L n) hφ hHL hHL0
  have H' : Tendsto (fun n=>log (f (k' n) n:ℝ)/logScale n (Phase.S k' n)) atTop (𝓝 1) := by
    rcases hg.eq_or_lt with h|h
    · rw [←h] at hHL'
      exact unified_subcritical hmert k' hk' hSL' hHL'
    · exact unified_critical hmert k' h hk' hSL' hSX' hHL'
  apply (H'.comp hφ.tendsto_atTop).congr
  intro i
  simp only [Function.comp_apply,Phase.S,k',Phase.extendSeq_eq]

theorem unified_top_subseq (hmert:Param.PublishedTwoSidedMertens) (k φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hk:∀ᶠ i in atTop,(φ i).primeCounting<k (φ i) ∧ k (φ i)≤φ i)
    (hSL:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop atTop)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0))
    (hHL:Tendsto (fun i=>H (Phase.S k) (φ i)/L (φ i)) atTop atTop) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/logScale (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  obtain ⟨hZL,hZX,hZHL⟩ := supercriticalZ_shape
  obtain ⟨hk0,hSL0,hSX0,_⟩ := filler_growth hZL hZX
  have hHL0 := filler_HL_top hZL hZX hZHL
  let k' := Phase.extendSeq φ k (fillerK supercriticalZ)
  have hk' : ∀ᶠ n in atTop,n.primeCounting<k' n ∧ k' n≤n := Phase.eventually_extendSeq (P:=fun n x=>n.primeCounting<x ∧ x≤n) hφ hk hk0
  have hSL' : Tendsto (fun n=>Phase.S k' n/L n) atTop atTop :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/L n) hφ hSL hSL0
  have hSX' : Tendsto (fun n=>Phase.S k' n/X n) atTop (𝓝 0) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/X n) hφ hSX hSX0
  have hHL' : Tendsto (fun n=>H (Phase.S k') n/L n) atTop atTop :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))^2/X n/L n) hφ hHL hHL0
  have H' := unified_supercritical hmert k' hk' hSL' hSX' hHL'
  apply (H'.comp hφ.tendsto_atTop).congr
  intro i; simp only [Function.comp_apply,Phase.S,k',Phase.extendSeq_eq]

/-- The unified logarithmic asymptotic in the entire super-polylogarithmic
excess regime, allowing arbitrary oscillation of H/L. -/
theorem erdos_983_unified_divergent (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hSL:Tendsto (fun n=>Phase.S k n/L n) atTop atTop)
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScale n (Phase.S k n)) atTop (𝓝 1) := by
  let a := fun n=>H (Phase.S k) n/L n
  have ha : ∀ᶠ n in atTop,0≤a n := by
    filter_upwards [L_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0] with n hL hX
    unfold a H; positivity
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  have hN := hφ.tendsto_atTop
  by_cases hd : Tendsto (a∘φ) atTop atTop
  · have H' := unified_top_subseq hmert k φ hφ (hN.eventually hk) (hSL.comp hN) (hSX.comp hN) hd
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hφall i).1 hi
  · rw [tendsto_atTop] at hd
    push Not at hd
    obtain ⟨B,hB⟩ := hd
    have hfreq : ∃ᶠ i in atTop,(a∘φ) i<B := hB
    obtain ⟨ψ,hψ,hψall⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨gamma,hg,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq
      (x:=a∘φ∘ψ) (fun i=>⟨(hφall (ψ i)).2,(hψall i).le⟩ : ∀ i,(a∘φ∘ψ) i∈Set.Icc 0 B)
    have hN' := (hφ.comp (hψ.comp hχ)).tendsto_atTop
    have H' := unified_finite_subseq hmert k (φ∘ψ∘χ) (hφ.comp (hψ.comp hχ)) hg.1
      (hN'.eventually hk) (hSL.comp hN') (hSX.comp hN') hlim
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hφall (ψ (χ i))).1 hi

#print axioms erdos_983_unified_divergent
end Erdos983Intermediate.Growth
