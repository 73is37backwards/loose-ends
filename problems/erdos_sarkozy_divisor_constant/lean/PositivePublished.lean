module
public import problems.erdos_sarkozy_divisor_constant.lean.WeightCut
public import problems.erdos_sarkozy_divisor_constant.lean.WeightedProfiles
public import problems.erdos_sarkozy_divisor_constant.lean.LowerGate
public import problems.erdos_sarkozy_divisor_constant.lean.ShiftedHarmonic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical
set_option autoImplicit false

/-- Euler product with a uniformly bounded reciprocal-prime correction. -/
theorem weighted_euler_exp (P:Finset ℕ) {N:ℕ} (hP:∀p∈P,2≤p ∧ p≤N)
    (z:ℕ→ℝ) (hz:∀p∈P,0≤z p ∧ z p≤1) :
    (∏p∈P,(1+z p/((p:ℝ)-1)))≤exp ((∑p∈P,z p/(p:ℝ))+2) := by
  have H : ∀p∈P,z p/((p:ℝ)-1)≤z p/(p:ℝ)+2/(p:ℝ)^2 := by
    intro p hp
    have H2 : (2:ℝ)≤p := by exact_mod_cast (hP p hp).1
    have H1 : 0<(p:ℝ)-1 := by linarith
    have H0 : 0<(p:ℝ) := by linarith
    have B : (1:ℝ)/((p:ℝ)-1)≤1/(p:ℝ)+2/(p:ℝ)^2 := by
      field_simp
      nlinarith
    have C := mul_le_mul_of_nonneg_left B (hz p hp).1
    have D := mul_le_mul_of_nonneg_right (hz p hp).2 (show 0≤2/(p:ℝ)^2 by positivity)
    rw [mul_add,mul_one_div,mul_one_div] at C
    linarith
  have hsub : P⊆Ioc 1 N := by
    intro p hp
    exact mem_Ioc.mpr ⟨by have := (hP p hp).1; omega,(hP p hp).2⟩
  have HT : ∑p∈P,1/(p:ℝ)^2≤1 := by
    calc
      _≤∑p∈Ioc 1 N,1/(p:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
      _≤_ := by
        by_cases hN:1≤N
        · have H := sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : (1:ℕ)≠0) hN
          simpa [one_div] using H.trans (sub_le_self _ (by positivity : 0≤(N:ℝ)⁻¹))
        · have he : N=0 := by omega
          simp [he]
  have hs : ∑p∈P,z p/((p:ℝ)-1)≤(∑p∈P,z p/(p:ℝ))+2 := by
    calc
      _≤∑p∈P,(z p/(p:ℝ)+2/(p:ℝ)^2) := sum_le_sum H
      _=(∑p∈P,z p/(p:ℝ))+2*(∑p∈P,1/(p:ℝ)^2) := by
        rw [sum_add_distrib,mul_sum]
        congr 1
        apply sum_congr rfl
        intro p hp
        ring
      _≤_ := by linarith
  calc
    _≤∏p∈P,exp (z p/((p:ℝ)-1)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 : (2:ℝ)≤p := by exact_mod_cast (hP p hp).1
        exact add_nonneg one_pos.le (div_nonneg (hz p hp).1 (by linarith))
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (z p/((p:ℝ)-1))
    _=exp (∑p∈P,z p/((p:ℝ)-1)) := (Real.exp_sum _ _).symm
    _≤_ := Real.exp_le_exp.mpr hs

noncomputable def lowerLaplace (θ s:ℝ) (n p:ℕ) : ℝ :=
  exp (-(s/ell n)*ampLog (ampPrimes θ n) (ampWeight n) p)

theorem lower_laplace_le {θ s:ℝ} (hθ:0<θ) (hθ1:θ<1) (hs:0<s) (hm:PublishedMertens) :
    ∀ᶠ n in atTop, (∀p∈(lowerCut θ n).primesLE,0≤lowerLaplace θ s n p ∧ lowerLaplace θ s n p≤1) ∧
      (∀p∈ampPrimes θ n, lowerLaplace θ s n p≤
        exp (s*log (32*ell n)/ell n)*lowerProfile s (ell p/ell n)) := by
  filter_upwards [amp_weight_props hm hθ hθ1,log_scale_error_eventual hθ hθ1,ell_top.eventually_gt_atTop 0] with n haN herror hL
  refine ⟨?_,?_⟩
  · intro p hp
    have hlog : 0≤ampLog (ampPrimes θ n) (ampWeight n) p := by
      unfold ampLog
      split_ifs with hp'
      · have hp2 : (2:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
        exact Real.log_nonneg (by nlinarith [(haN.2.1 p hp').1])
      · rfl
    exact ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [div_nonneg hs.le hL.le]) hlog)⟩
  · intro p hp
    unfold lowerLaplace lowerProfile
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have J := mul_le_mul_of_nonpos_left (herror p hp).1 (show -(s/ell n)≤0 by linarith [div_nonneg hs.le hL.le])
    apply J.trans_eq
    field_simp [hL.ne']
    ring

theorem lower_euler_eventual {a s:ℝ} (hm:PublishedMertens) (ha:IsRoot a) (hs:0<s) :
    ∀ ε>0,∀ᶠ n in atTop,
      (∏p∈(lowerCut (a/2) n).primesLE,(1+lowerLaplace (a/2) s n p/((p:ℝ)-1)))≤
        exp ((lowerF a s+ε)*ell n) := by
  let θ:=a/2
  have hθ : 0<θ := by dsimp [θ]; linarith [ha.1]
  have hθ1 : θ<1 := by dsimp [θ]; linarith [ha.2.1]
  obtain ⟨C,hC,hHB⟩ := harmonic_cut_bounds hm hθ
  have hweighted := lower_weighted_tendsto hm ha hs (L:=ell) (v:=fun _=>θ) ell_top
    (Eventually.of_forall (fun _=>⟨hθ.le,hθ1.le⟩)) tendsto_const_nhds
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto (ell_top.const_mul_atTop (show (0:ℝ)<32 by norm_num))).tendsto_div_nhds_zero.const_mul (32*s)
  have hsmall : Tendsto (fun n=>s*log (32*ell n)/ell n) atTop (𝓝 0) := by
    simp only [mul_zero] at hlog
    apply hlog.congr'
    filter_upwards [ell_top.eventually_gt_atTop 0] with n hn
    change 32*s*(log (32*ell n)/(32*ell n))=_
    field_simp [hn.ne']
  have hfac := Real.continuous_exp.continuousAt.tendsto.comp hsmall
  simp only [Real.exp_zero] at hfac
  have hoff : Tendsto (fun n=>(log (ell n)+C+2)/ell n) atTop (𝓝 0) := by
    have H := (Real.isLittleO_log_id_atTop.comp_tendsto ell_top).tendsto_div_nhds_zero
    have J := (tendsto_const_nhds (x:=(C+2:ℝ)) (f:=atTop)).div_atTop ell_top
    apply (show Tendsto (fun n=>log (ell n)/ell n + (C+2)/ell n) atTop (𝓝 0) by simpa using H.add J).congr
    intro n
    rw [←add_div]
    ring_nf
  have H := (hfac.mul hweighted).add hoff
  simp only [one_mul,add_zero] at H
  have H' : Tendsto (fun n=>(exp (s*log (32*ell n)/ell n)*weightedPrimeSum (ell n) θ (lowerProfile s)+log (ell n)+C+2)/ell n) atTop (𝓝 (lowerF a s)) := by
    apply H.congr
    intro n
    simp only [Function.comp_apply]
    rw [←mul_div_assoc,←add_div]
    ring_nf
  intro ε he
  filter_upwards [hHB,lower_laplace_le hθ hθ1 hs hm,ell_top.eventually_gt_atTop (log 3),
    H'.eventually_lt_const (show lowerF a s<lowerF a s+ε by linarith)] with n hHB hLap hL hlim
  have hl : 0<ell n := (Real.log_pos (by norm_num:(1:ℝ)<3)).trans hL
  let B:= (lowerCut θ n).primesLE
  let P:=ampPrimes θ n
  let z:=lowerLaplace θ s n
  have hP : P⊆B := filter_subset _ _
  have hsub : P⊆primeSet (θ*ell n) := by
    intro p hp
    obtain ⟨hp0,hpe⟩ := mem_filter.mp hp
    have hp3 : 3≤p := by
      have J : (3:ℝ)<p := (show (3:ℝ)<exp (ell n) by
        rw [←Real.exp_log (by norm_num:(0:ℝ)<3)]
        exact Real.exp_lt_exp.mpr hL).trans_le hpe
      exact_mod_cast J.le
    exact mem_filter.mpr ⟨by simpa only [lowerCut_eq_primeCut] using hp0,hp3⟩
  have hon : ∑p∈P,z p/(p:ℝ) ≤
      exp (s*log (32*ell n)/ell n)*weightedPrimeSum (ell n) θ (lowerProfile s) := by
    calc
      _≤∑p∈P,(exp (s*log (32*ell n)/ell n)*lowerProfile s (ell p/ell n))/(p:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_right (hLap.2 p hp) (by positivity)
      _=exp (s*log (32*ell n)/ell n)*∑p∈P, (1:ℝ)/p*lowerProfile s (ell p/ell n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by unfold lowerProfile; positivity)
  have hOFF : ∑p∈B\P,z p/(p:ℝ)≤log (ell n)+C := by
    calc
      _≤∑p∈B\P,(1:ℝ)/p := sum_le_sum (fun p hp=>div_le_div_of_nonneg_right (hLap.1 p (mem_sdiff.mp hp).1).2 (by positivity))
      _≤_ := hHB.2
  have hsum : ∑p∈B,z p/(p:ℝ)≤exp (s*log (32*ell n)/ell n)*weightedPrimeSum (ell n) θ (lowerProfile s)+log (ell n)+C := by
    rw [←sum_sdiff hP]
    linarith
  have hprod := weighted_euler_exp B (N:=lowerCut θ n)
    (fun p hp=>⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩) z hLap.1
  apply hprod.trans
  apply Real.exp_le_exp.mpr
  have hlim' := (div_lt_iff₀ hl).mp hlim
  linarith

theorem positive_published_gate (hm:PublishedMertens) {a:ℝ} (ha:IsRoot a) (A:Set ℕ) :
    ∀ s>0,∀ g>0,∀ τ>s*g+lowerF a s,
      ∀ᶠ n in atTop,τ*ell n<log (H A (lowerCut (a/2) n))→g*(ell n)^2≤log (D A n:ℝ) := by
  intro s hs g hg τ hτ
  have hθ : 0<a/2 := by linarith [ha.1]
  have hθ1 : a/2<1 := by linarith [ha.2.1]
  apply positive_gate_of_euler ha hs hg hτ A (ampPrimes (a/2)) ampWeight
  · exact amp_weight_props hm hθ hθ1
  · exact lower_euler_eventual hm ha hs

#print axioms weighted_euler_exp
#print axioms lower_euler_eventual
#print axioms positive_published_gate
end ErdosSarkozySharp
