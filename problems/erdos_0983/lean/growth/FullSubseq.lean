module
public import problems.erdos_0983.lean.growth.FullScale
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The remaining positive-exponent premise for the generic subsequence
transfer; the concrete piecewise theorem will discharge this premise. -/
def FullFixedExponent : Prop :=
  ∀ (k:ℕ→ℕ) (a:ℝ), 0≤a → a<1 →
    (∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n) →
    Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a) →
    Tendsto (fun n=>log (f (k n) n:ℝ)/X n) atTop (𝓝 (polyFullExponent a))

theorem full_zero_filler :
    let k0 := fun n:ℕ=>n.primeCounting+1
    (∀ᶠ n in atTop,n.primeCounting<k0 n ∧ k0 n≤n) ∧
    Tendsto (fun n=>log ((k0 n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 0) := by
  dsimp only
  refine ⟨?_,?_⟩
  · filter_upwards [Param.prime_counting_density_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num),
      eventually_gt_atTop (0:ℕ)] with n hn hn0
    have H := (div_lt_iff₀ (show (0:ℝ)<n by exact_mod_cast hn0)).mp hn
    have J : n.primeCounting<n := by rw [one_mul] at H; exact_mod_cast H
    omega
  · simpa only [Nat.add_sub_cancel_left,Nat.cast_one,Real.log_one,zero_div] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop) : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))

theorem full_any_filler {a:ℝ} (ha:0≤a) (ha1:a<1) :
    ∃ k0:ℕ→ℕ, (∀ᶠ n in atTop,n.primeCounting<k0 n ∧ k0 n≤n) ∧
    Tendsto (fun n=>log ((k0 n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    exact ⟨fun n=>n.primeCounting+1,full_zero_filler⟩
  · exact ⟨fun n=>n.primeCounting+sampleY (a*X n),poly_positive_filler h ha1⟩

theorem full_exact_subseq (hexact:FullFixedExponent) {k φ:ℕ→ℕ} (hφ:StrictMono φ)
    {a:ℝ} (ha:0≤a) (ha1:a<1)
    (hk:∀ᶠ i in atTop,(φ i).primeCounting<k (φ i) ∧ k (φ i)≤φ i)
    (hta:Tendsto (fun i=>log ((k (φ i)-(φ i).primeCounting:ℕ):ℝ)/X (φ i)) atTop (𝓝 a)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/X (φ i)) atTop (𝓝 (polyFullExponent a)) := by
  obtain ⟨k0,hk0,hta0⟩ := full_any_filler ha ha1
  let k' := Phase.extendSeq φ k k0
  have hk' : ∀ᶠ n in atTop,n.primeCounting<k' n ∧ k' n≤n :=
    Phase.eventually_extendSeq (P:=fun n x=>n.primeCounting<x ∧ x≤n) hφ hk hk0
  have hta' : Tendsto (fun n=>log ((k' n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a) :=
    Phase.tendsto_extendSeq (g:=fun n x=>log ((x-n.primeCounting:ℕ):ℝ)/X n) hφ hta hta0
  apply ((hexact k' a ha ha1 hk' hta').comp hφ.tendsto_atTop).congr
  intro i
  simp only [Function.comp_apply,k',Phase.extendSeq_eq]

theorem full_poly_subseq (ld:Param.PublishedLD) (hmert:Param.PublishedTwoSidedMertens)
    (hexact:FullFixedExponent) (k φ:ℕ→ℕ) (hφ:StrictMono φ)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hsmall:Tendsto (fun n=>(k n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    {δ:ℝ} (hd:0≤δ) (hd1:δ≤1)
    (hSX:Tendsto (fun i=>Phase.S k (φ i)/X (φ i)) atTop (𝓝 δ)) :
    Tendsto (fun i=>log (f (k (φ i)) (φ i):ℝ)/fullPolyLogScale (φ i) (Phase.S k (φ i))) atTop (𝓝 1) := by
  rcases hd.eq_or_lt with h|h
  · subst δ
    have H := poly_full_subseq ld hmert k φ hφ hk hsmall (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)<1/2) hSX
    apply H.congr'
    filter_upwards [full_scale_eqv_zero hSX] with i hi
    rw [hi]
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
    exact unified_common_ratio (polyFullExponent_pos (by linarith : 1-δ<1))
      (full_exact_subseq hexact hφ (by linarith) (by linarith) (hN.eventually hk) hta)
      (full_positive_scale hφ h hSX) ((X_tendsto.comp hN).eventually_gt_atTop 0 |>.mono (fun _ H=>H.ne'))

#print axioms full_zero_filler
#print axioms full_exact_subseq
#print axioms full_poly_subseq
end Erdos983Intermediate.Growth
