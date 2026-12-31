module
public import problems.erdos_0983.lean.growth.FullSubseq
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The full oscillating logarithmic profile follows from the fixed
polynomial-excess exponent theorem and the previously verified
near-linear-excess asymptotic. The fixed theorem is an explicit argument,
not an assumed axiom. -/
theorem erdos_983_full_oscillating_from_fixed (ld:Param.PublishedLD)
    (hmert:Param.PublishedTwoSidedMertens) (hexact:FullFixedExponent) (k:ℕ→ℕ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/fullPolyLogScale n (Phase.S k n)) atTop (𝓝 1) := by
  let a := fun n=>Phase.S k n/X n
  have hS := Phase.sparse_S_top (hk.mono (fun _ H=>H.1)) hsmall
  have ha : ∀ᶠ n in atTop,a n∈Set.Icc (0:ℝ) 1 := by
    filter_upwards [hS.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop 0,hk,
      eventually_gt_atTop (0:ℕ)] with n hs hx hkn hn
    have hN : (0:ℝ)<n := by exact_mod_cast hn
    have ht : (1:ℝ)≤(excess n (k n):ℕ) := by
      exact_mod_cast (show 1≤excess n (k n) from by unfold excess; omega)
    have ht0 : (0:ℝ)<(excess n (k n):ℕ) := by linarith
    have hSn : Phase.S k n≤X n := by
      unfold Phase.S X
      exact Real.log_le_log (div_pos hN ht0) (div_le_self hN.le ht)
    exact ⟨div_nonneg hs.le hx.le,(div_le_iff₀ hx).mpr (by simpa using hSn)⟩
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ,hφ,hφall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  obtain ⟨δ,hδ,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (x:=a∘φ) (fun i=>(hφall i).2 : ∀ i,(a∘φ) i∈Set.Icc 0 1)
  have H' := full_poly_subseq ld hmert hexact k (φ∘ψ) (hφ.comp hψ) hk hsmall hδ.1 hδ.2 hlim
  obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
  exact (hφall (ψ i)).1 hi

#print axioms erdos_983_full_oscillating_from_fixed
end Erdos983Intermediate.Growth
