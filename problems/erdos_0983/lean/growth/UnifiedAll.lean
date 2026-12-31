module
public import problems.erdos_0983.lean.growth.UnifiedOscillating
public import problems.erdos_0983.lean.growth.UnifiedFinite
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem logScaleAll_eq_of_SL {S:ℕ→ℝ} (hSL:Tendsto (fun n=>S n/L n) atTop atTop) :
    ∀ᶠ n in atTop,logScaleAll n (S n)=logScale n (S n) := by
  filter_upwards [hSL.eventually_ge_atTop 1,L_tendsto.eventually_gt_atTop 0] with n h hL
  have H := (le_div_iff₀ hL).mp h
  rw [one_mul] at H
  unfold logScaleAll logScale
  exact max_eq_right ((Real.log_le_log hL H).trans (le_max_left _ _))

/-- Divergent S/L subsequences can be filled by the subcritical canonical
sequence without prescribing any H/L behaviour on their complement. -/
theorem unified_divergent_subseq (hmert:Param.PublishedTwoSidedMertens) (k φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hk:∀ᶠ i in atTop,(φ i).primeCounting<k (φ i) ∧ k (φ i)≤φ i)
    (hSL:Tendsto (fun i=>Phase.S k (φ i)/L (φ i)) atTop atTop)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/logScaleAll (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  obtain ⟨hZL,hZX,_⟩ := subcriticalZ_shape
  obtain ⟨hk0,hSL0,hSX0,_⟩ := filler_growth hZL hZX
  let k' := Phase.extendSeq φ k (fillerK subcriticalZ)
  have hk' : ∀ᶠ n in atTop,n.primeCounting<k' n ∧ k' n≤n := Phase.eventually_extendSeq (P:=fun n x=>n.primeCounting<x ∧ x≤n) hφ hk hk0
  have hSL' : Tendsto (fun n=>Phase.S k' n/L n) atTop atTop :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/L n) hφ hSL hSL0
  have hSX' : Tendsto (fun n=>Phase.S k' n/X n) atTop (𝓝 0) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((n:ℝ)/(excess n x:ℝ))/X n) hφ hSX hSX0
  have H' := erdos_983_unified_divergent hmert k' hk' hSL' hSX'
  have J : Tendsto (fun n=>log (f (k' n) n:ℝ)/logScaleAll n (Phase.S k' n)) atTop (𝓝 1) := by
    apply H'.congr'
    filter_upwards [logScaleAll_eq_of_SL hSL'] with n hn
    rw [hn]
  apply (J.comp hφ.tendsto_atTop).congr
  intro i; simp only [Function.comp_apply,Phase.S,k',Phase.extendSeq_eq]

/-- A single logarithmic asymptotic for every sparse k with sub-polynomial
relative deficit, including arbitrary oscillation of both transition ratios. -/
theorem erdos_983_unified_logarithmic (ld:Param.PublishedLD)
    (hmert:Param.PublishedTwoSidedMertens) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hSX:Tendsto (fun n=>Phase.S k n/X n) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/logScaleAll n (Phase.S k n)) atTop (𝓝 1) := by
  let a := fun n=>Phase.S k n/L n
  have hk' := hk.mono (fun _ H=>H.1)
  have hS := Phase.sparse_S_top hk' hsmall
  have ha : ∀ᶠ n in atTop,0≤a n := by
    filter_upwards [hS.eventually_gt_atTop 0,L_tendsto.eventually_gt_atTop 0] with n hs hL
    exact div_nonneg hs.le hL.le
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  have hN := hφ.tendsto_atTop
  by_cases hd : Tendsto (a∘φ) atTop atTop
  · have H' := unified_divergent_subseq hmert k φ hφ (hN.eventually hk) hd (hSX.comp hN)
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hφall i).1 hi
  · rw [tendsto_atTop] at hd
    push Not at hd
    obtain ⟨B,hB⟩ := hd
    have hfreq : ∃ᶠ i in atTop,(a∘φ) i<B := hB
    obtain ⟨ψ,hψ,hψall⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨alpha,halpha,χ,hχ,hlim⟩ := isCompact_Icc.tendsto_subseq
      (x:=a∘φ∘ψ) (fun i=>⟨(hφall (ψ i)).2,(hψall i).le⟩ : ∀ i,(a∘φ∘ψ) i∈Set.Icc 0 B)
    have H' := finite_log_subseq ld (Phase.two_sided_implies_upper hmert) (hφ.comp (hψ.comp hχ)) halpha.1 hk' hsmall hlim
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hφall (ψ (χ i))).1 hi

#print axioms erdos_983_unified_logarithmic
end Erdos983Intermediate.Growth
