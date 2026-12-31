module
public import problems.erdos_0983.lean.growth.PolySmooth
public import problems.erdos_0983.lean.growth.WideExact
public import problems.erdos_0983.lean.growth.UnifiedAll
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem poly_zero_subseq_old (ld:Param.PublishedLD) (hmert:Param.PublishedTwoSidedMertens)
    (k φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/logScaleAll (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  let a := fun n=>Phase.S k n/L n
  have hk' := hk.mono (fun _ H=>H.1)
  have hS := Phase.sparse_S_top hk' hsmall
  have ha : ∀ᶠ i in atTop,0≤a (φ i) := by
    filter_upwards [(hS.comp hφ.tendsto_atTop).eventually_gt_atTop 0,(L_tendsto.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with n hs hL
    exact div_nonneg hs.le hL.le
  by_contra hn
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨ψ,hψ,hψall⟩ := extraction_of_frequently_atTop (hbad.and_eventually ha)
  have hN := (hφ.comp hψ).tendsto_atTop
  by_cases hd : Tendsto (fun i=>a (φ (ψ i))) atTop atTop
  · have H' := unified_divergent_subseq hmert k (φ∘ψ) (hφ.comp hψ) (hN.eventually hk) hd (hSX.comp hψ.tendsto_atTop)
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hψall i).1 hi
  · rw [tendsto_atTop] at hd
    push Not at hd
    obtain ⟨B,hB⟩ := hd
    have hfreq : ∃ᶠ i in atTop,a (φ (ψ i))<B := hB
    obtain ⟨χ,hχ,hχall⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨alpha,halpha,ω,hω,hlim⟩ := isCompact_Icc.tendsto_subseq
      (x:=a∘φ∘ψ∘χ) (fun i=>⟨(hψall (χ i)).2,(hχall i).le⟩ : ∀ i,(a∘φ∘ψ∘χ) i∈Set.Icc 0 B)
    have H' := finite_log_subseq ld (Phase.two_sided_implies_upper hmert) (hφ.comp (hψ.comp (hχ.comp hω))) halpha.1 hk' hsmall hlim
    obtain ⟨i,hi⟩ := (H'.eventually_mem hU).exists
    exact (hψall (χ (ω i))).1 hi

theorem poly_positive_filler {a:ℝ} (ha:0<a) (ha1:a<1) :
    let k0 := fun n=>n.primeCounting+sampleY (a*X n)
    (∀ᶠ n in atTop,n.primeCounting<k0 n ∧ k0 n≤n) ∧
    Tendsto (fun n=>log ((k0 n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a) := by
  dsimp only
  have hraw := X_tendsto.const_mul_atTop ha
  have hlog : Tendsto (fun n=>log (sampleY (a*X n):ℝ)/X n) atTop (𝓝 a) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [hraw.eventually_ge_atTop (log 4),X_tendsto.eventually_gt_atTop 0,X_tendsto.eventually_gt_atTop (log 2/(a-b))] with n h hn hlarge
      have H := (sample_floor_log h).2.1
      have J := (div_lt_iff₀ (sub_pos.mpr hb)).mp hlarge
      exact (lt_div_iff₀ hn).mpr (by nlinarith)
    · intro b hb
      filter_upwards [hraw.eventually_ge_atTop (log 4),X_tendsto.eventually_gt_atTop 0] with n h hn
      have H := (sample_floor_log h).2.2
      exact (div_lt_iff₀ hn).mpr (H.trans_lt (mul_lt_mul_of_pos_right hb hn))
  have hdensity : Tendsto (fun n=>(sampleY (a*X n):ℝ)/n) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (X_tendsto.const_mul_atTop (show 0<1-a by linarith)))
    apply squeeze_zero' (Eventually.of_forall (fun n=>by positivity)) ?_ H
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    have h := Nat.floor_le (show 0≤exp (a*X n) by positivity)
    change (sampleY (a*X n):ℝ)≤exp (-((1-a)*X n))*(n:ℝ)
    rw [←Real.exp_log hnR,←Real.exp_add]
    rw [show -((1-a)*X n)+log (n:ℝ)=a*X n by unfold X; ring]
    exact h
  have hK := Param.prime_counting_density_zero.add hdensity
  simp only [zero_add] at hK
  refine ⟨?_,?_⟩
  · filter_upwards [hraw.eventually_ge_atTop (log 4),hK.eventually_lt_const (show (0:ℝ)<1 by norm_num),eventually_gt_atTop (0:ℕ)] with n h hl hn
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have h2 := (sample_floor_log h).1
    have H : ((n.primeCounting+sampleY (a*X n):ℕ):ℝ)/n<1 := by simpa [Nat.cast_add,add_div] using hl
    have J := (div_lt_iff₀ hnR).mp H
    rw [one_mul] at J
    exact ⟨by omega,by exact_mod_cast J.le⟩
  · simpa only [Nat.add_sub_cancel_left] using hlog

theorem poly_positive_subseq {k φ:ℕ→ℕ} (hmert:Param.PublishedTwoSidedMertens) (hφ:StrictMono φ)
    {a:ℝ} (ha:1/2<a) (ha1:a<1)
    (hk:∀ᶠ i in atTop,(φ i).primeCounting<k (φ i) ∧ k (φ i)≤φ i)
    (hta:Tendsto (fun i=>log ((k (φ i)-(φ i).primeCounting:ℕ):ℝ)/X (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/X (φ i)) atTop (𝓝 (polyExponent a)) := by
  let k0 := fun n=>n.primeCounting+sampleY (a*X n)
  obtain ⟨hk0,hta0⟩ := poly_positive_filler (show 0<a by linarith) ha1
  let k' := Phase.extendSeq φ k k0
  have hk' : ∀ᶠ n in atTop,n.primeCounting<k' n ∧ k' n≤n := Phase.eventually_extendSeq (P:=fun n x=>n.primeCounting<x ∧ x≤n) hφ hk hk0
  have hta' : Tendsto (fun n=>log ((k' n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((x-n.primeCounting:ℕ):ℝ)/X n) hφ hta hta0
  apply ((erdos_983_polynomial_exact hmert k' ha ha1 hk' hta').comp hφ.tendsto_atTop).congr
  intro i
  simp only [Function.comp_apply,k',Phase.extendSeq_eq]

#print axioms poly_positive_subseq
#print axioms poly_zero_subseq_old
end Erdos983Intermediate.Growth
