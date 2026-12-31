module
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
public import problems.erdos_sarkozy_divisor_constant.lean.LowMass
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

noncomputable def ampPrimes (θ:ℝ) (n:ℕ) : Finset ℕ :=
  (lowerCut θ n).primesLE.filter (fun p=>exp (ell n)≤(p:ℝ))

noncomputable def ampWeight (n p:ℕ) : ℝ :=
  exp (ell n)/(16*ell n*(p:ℝ)*log (p:ℝ))

theorem lowerCut_eq_primeCut (θ:ℝ) (n:ℕ) : lowerCut θ n=primeCut (θ*ell n) := rfl

theorem ell_exp_eq_log {n:ℕ} (hn:1<n) : exp (ell n)=log (n:ℝ) := by
  unfold ell
  exact Real.exp_log (Real.log_pos (by exact_mod_cast hn))

theorem lowerCut_size_eventual {θ:ℝ} (hθ:0<θ) (hθ1:θ<1) :
    ∀ᶠ n in atTop, 2≤lowerCut θ n ∧ (lowerCut θ n)^8≤n := by
  filter_upwards [ell_top.eventually_gt_atTop 0,
    (ell_top.const_mul_atTop (sub_pos.mpr hθ1)).eventually_ge_atTop (log 8),eventually_gt_atTop (1:ℕ)] with n hL hlarge hn
  let y:=lowerCut θ n
  have hz : 0≤θ*ell n := by positivity
  have hy : 2≤y := primeCut_ge_two hz
  have hyR : 0<(y:ℝ) := by exact_mod_cast (show 0<y by omega)
  have he : ell y≤θ*ell n := (primeCut_iff hy hz).mp le_rfl
  have hlogY : 0<log (y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hlogY' : log (y:ℝ)≤exp (θ*ell n) := by
    have H := Real.exp_le_exp.mpr he
    rw [show ell y=log (log (y:ℝ)) from rfl,Real.exp_log hlogY] at H
    exact H
  have h8 : (8:ℝ)≤exp ((1-θ)*ell n) := by
    have H := Real.exp_le_exp.mpr hlarge
    rw [Real.exp_log (by norm_num: (0:ℝ)<8)] at H
    exact H
  have Hbig : 8*exp (θ*ell n)≤exp (ell n) := calc
    _≤exp ((1-θ)*ell n)*exp (θ*ell n) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _=exp (ell n) := by rw [←Real.exp_add]; congr 1; ring
  have H : log ((y:ℝ)^8)≤log (n:ℝ) := by
    rw [Real.log_pow]
    calc
      _≤8*exp (θ*ell n) := by norm_num; linarith
      _≤_ := Hbig.trans_eq (ell_exp_eq_log hn)
  have J := (Real.log_le_log_iff (by positivity : 0<(y:ℝ)^8) (by exact_mod_cast (show 0<n by omega))).mp H
  exact ⟨hy,by exact_mod_cast J⟩

theorem harmonic_cut_bounds (hm:PublishedMertens) {θ:ℝ} (hθ:0<θ) :
    ∃ C:ℝ,0≤C ∧ ∀ᶠ n in atTop,
      primeHarmonic (lowerCut θ n)≤θ*ell n+C ∧
      (∑ p∈(lowerCut θ n).primesLE\ampPrimes θ n, (1:ℝ)/p)≤log (ell n)+C := by
  obtain ⟨C,hC,hM⟩ := hm.1
  refine ⟨C,hC,?_⟩
  filter_upwards [ell_top.eventually_ge_atTop 1] with n hn
  have hz : 0≤θ*ell n := by positivity
  have hy : 2≤lowerCut θ n := primeCut_ge_two hz
  have he : ell (lowerCut θ n)≤θ*ell n := (primeCut_iff hy hz).mp le_rfl
  have hbound := (abs_le.mp (hM _ hy)).2
  refine ⟨by linarith,?_⟩
  have hlog : 0≤log (ell n) := Real.log_nonneg hn
  have hsub : (lowerCut θ n).primesLE\ampPrimes θ n ⊆ (primeCut (log (ell n))).primesLE := by
    intro p hp
    have hpP := (mem_sdiff.mp hp).1
    have hpp := (Nat.mem_primesLE.mp hpP).2
    have hple : (p:ℝ)<exp (ell n) := by
      by_contra! h
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpP,h⟩)
    have hlogp : log (p:ℝ)≤ell n := by
      have H := Real.log_le_log (by exact_mod_cast hpp.pos) hple.le
      simpa only [Real.log_exp] using H
    have he' : ell p≤log (ell n) := Real.log_le_log (Real.log_pos (by exact_mod_cast hpp.one_lt)) hlogp
    exact Nat.mem_primesLE.mpr ⟨(primeCut_iff hpp.two_le hlog).mpr he',hpp⟩
  calc
    _ ≤ primeHarmonic (primeCut (log (ell n))) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _ ≤ _ := by
      have hC2 := primeCut_ge_two hlog
      have hM2 := (abs_le.mp (hM _ hC2)).2
      have hcut := (primeCut_iff hC2 hlog).mp le_rfl
      linarith

theorem amp_weight_props (hm:PublishedMertens) {θ:ℝ} (hθ:0<θ) (hθ1:θ<1) :
    ∀ᶠ n in atTop,
    (∀ p∈ampPrimes θ n,Nat.Prime p) ∧
    (∀ p∈ampPrimes θ n,0≤ampWeight n p ∧ ampWeight n p≤1) ∧
    1<n ∧ 1≤lowerCut θ n ∧ (lowerCut θ n)^8≤n ∧
    (∑ p∈ampPrimes θ n,log (p:ℝ)*ampWeight n p)≤log (n:ℝ)/8 := by
  obtain ⟨C,hC,hHB⟩ := harmonic_cut_bounds hm hθ
  filter_upwards [hHB,lowerCut_size_eventual hθ hθ1,
    ell_top.eventually_ge_atTop (max 1 C),eventually_gt_atTop (1:ℕ)] with n hHB hy hL hn
  have hL1:1≤ell n := (le_max_left _ _).trans hL
  have hCL:C≤ell n := (le_max_right _ _).trans hL
  have hP : ∀p∈ampPrimes θ n,Nat.Prime p :=
    fun p hp=>(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hW : ∀p∈ampPrimes θ n,0≤ampWeight n p ∧ ampWeight n p≤1 := by
    intro p hp
    have hp0 : 0<(p:ℝ) := by exact_mod_cast (hP p hp).pos
    have hpL : exp (ell n)≤(p:ℝ) := (mem_filter.mp hp).2
    have hlog : ell n≤log (p:ℝ) := by
      have H := Real.log_le_log (Real.exp_pos _) hpL
      simpa only [Real.log_exp] using H
    have hlog0 : 0<log (p:ℝ) := by linarith
    have hden : 0<16*ell n*(p:ℝ)*log (p:ℝ) := by positivity
    unfold ampWeight
    refine ⟨by positivity, (div_le_one hden).mpr ?_⟩
    have H : (p:ℝ)*1≤(p:ℝ)*log (p:ℝ) := mul_le_mul_of_nonneg_left (hL1.trans hlog) hp0.le
    have J : (p:ℝ)*(16*ell n)≤((p:ℝ)*log (p:ℝ))*(16*ell n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using H
    have K : (p:ℝ)≤(p:ℝ)*(16*ell n) := by nlinarith
    exact hpL.trans (K.trans (by nlinarith))
  have hs : ∑p∈ampPrimes θ n,(1:ℝ)/p≤2*ell n := by
    have H : ∑p∈ampPrimes θ n,(1:ℝ)/p≤primeHarmonic (lowerCut θ n) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)
    have J : θ*ell n+C≤2*ell n := by nlinarith
    exact H.trans (hHB.1.trans J)
  refine ⟨hP,hW,hn,by omega,hy.2,?_⟩
  have hEq : ∑p∈ampPrimes θ n,log (p:ℝ)*ampWeight n p =
      (exp (ell n)/(16*ell n))*∑p∈ampPrimes θ n,(1:ℝ)/p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp0 : (p:ℝ)≠0 := by exact_mod_cast (hP p hp).ne_zero
    have hpLog : log (p:ℝ)≠0 := (Real.log_pos (by exact_mod_cast (hP p hp).one_lt)).ne'
    unfold ampWeight
    field_simp [hp0,hpLog,show ell n≠0 by linarith]
  rw [hEq,ell_exp_eq_log hn]
  calc
    _ ≤ (log (n:ℝ)/(16*ell n))*(2*ell n) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp [show ell n≠0 by linarith]; ring

theorem log_scale_error_eventual {θ:ℝ} (hθ:0<θ) (hθ1:θ<1) :
    ∀ᶠ n in atTop, ∀p∈ampPrimes θ n,
      ell n-ell p-log (32*ell n)≤ampLog (ampPrimes θ n) (ampWeight n) p ∧
      ampLog (ampPrimes θ n) (ampWeight n) p≤ell n-ell p ∧
      (1-θ)*ell n/2≤ampLog (ampPrimes θ n) (ampWeight n) p := by
  have hgap:0<1-θ := sub_pos.mpr hθ1
  have ht := (ell_top.const_mul_atTop (show (0:ℝ)<32 by norm_num))
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto ht).tendsto_div_nhds_zero.const_mul (32:ℝ)
  have hlim : Tendsto (fun n=>log (32*ell n)/ell n) atTop (𝓝 0) := by
    simp only [mul_zero] at hlog
    apply hlog.congr'
    filter_upwards [ell_top.eventually_gt_atTop 0] with n hn
    change 32*(log (32*ell n)/(32*ell n))=_
    field_simp [hn.ne']
  filter_upwards [ell_top.eventually_ge_atTop (max 1 (128/(1-θ)^2)),
    hlim.eventually_lt_const (show 0<(1-θ)/2 by positivity)] with n hL herr
  intro p hp
  have hL1:1≤ell n := (le_max_left _ _).trans hL
  have hLL:0<ell n := by linarith
  have hp0 := (mem_filter.mp hp).1
  have hpP := (Nat.mem_primesLE.mp hp0).2
  have hpR:(2:ℝ)≤p := by exact_mod_cast hpP.two_le
  have hpp:0<(p:ℝ) := by linarith
  have hpLog:0<log (p:ℝ) := Real.log_pos (by linarith)
  have hz:0≤θ*ell n := by positivity
  have hpe : ell p≤θ*ell n := (primeCut_iff hpP.two_le hz).mp (Nat.mem_primesLE.mp hp0).1
  have hdiff : (1-θ)*ell n≤ell n-ell p := by linarith
  have hlarge : 32*ell n≤exp ((1-θ)*ell n) := by
    have H := Real.add_one_le_exp ((1-θ)*ell n/2)
    have H0 : 0≤(1-θ)*ell n/2 := by positivity
    have H' : ((1-θ)*ell n/2)^2≤exp ((1-θ)*ell n/2)^2 := by
      have J : (1-θ)*ell n/2≤exp ((1-θ)*ell n/2) := by linarith
      exact pow_le_pow_left₀ H0 J 2
    have hK : 128/(1-θ)^2≤ell n := (le_max_right _ _).trans hL
    have hK' := (div_le_iff₀ (sq_pos_of_pos hgap)).mp hK
    have J : 32*ell n≤((1-θ)*ell n/2)^2 := by
      have K := mul_le_mul_of_nonneg_left hK' hLL.le
      nlinarith
    exact J.trans (by
      calc
        _≤exp ((1-θ)*ell n/2)^2 := H'
        _=exp ((1-θ)*ell n) := by rw [pow_two,←Real.exp_add]; congr 1; ring)
  have he : 32*ell n≤exp (ell n-ell p) := hlarge.trans (Real.exp_le_exp.mpr hdiff)
  have heq : exp (ell n-ell p)=exp (ell n)/log (p:ℝ) := by
    rw [Real.exp_sub,show ell p=log (log (p:ℝ)) from rfl,Real.exp_log hpLog]
  let q:ℝ:=((p:ℝ)-1)*ampWeight n p
  have qeq : q=(1-1/(p:ℝ))*(exp (ell n-ell p)/(16*ell n)) := by
    unfold q ampWeight
    rw [heq]
    field_simp [hpp.ne',hpLog.ne',hLL.ne']
  have hfactorL : (1:ℝ)/2≤1-1/(p:ℝ) := by
    have J : (1:ℝ)/(p:ℝ)≤1/2 := (div_le_iff₀ hpp).mpr (by linarith)
    linarith
  have hfactorU : 1-1/(p:ℝ)≤1 := sub_le_self _ (by positivity)
  have hqL : exp (ell n-ell p)/(32*ell n)≤q := by
    rw [qeq]
    calc
      _= (1/2:ℝ)*(exp (ell n-ell p)/(16*ell n)) := by ring
      _≤_ := mul_le_mul_of_nonneg_right hfactorL (by positivity)
  have hqU : q≤exp (ell n-ell p)/(16*ell n) := by
    rw [qeq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactorU (by positivity : 0≤exp (ell n-ell p)/(16*ell n))
  have hq1 : 1≤q := ((le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using he)).trans hqL
  have hsum : 1+q≤exp (ell n-ell p) := by
    have J := (le_div_iff₀ (by positivity : 0<16*ell n)).mp hqU
    have K : 0<q := by linarith
    have H : 1+q≤2*q := by linarith
    have HH : 2*q≤q*(16*ell n) := by nlinarith
    exact H.trans (HH.trans J)
  have hL : ell n-ell p-log (32*ell n)≤log (1+q) := by
    have H := Real.log_le_log (by positivity : 0<exp (ell n-ell p)/(32*ell n)) (hqL.trans (show q≤1+q by linarith))
    rw [Real.log_div (by positivity) (by positivity),Real.log_exp] at H
    exact H
  have hU : log (1+q)≤ell n-ell p := by
    have H := Real.log_le_log (by linarith : 0<1+q) hsum
    simpa only [Real.log_exp] using H
  have herr' := (div_lt_iff₀ hLL).mp herr
  unfold ampLog
  rw [ite_eq_left hp]
  exact ⟨hL,hU,by linarith⟩

#print axioms amp_weight_props
#print axioms harmonic_cut_bounds
#print axioms log_scale_error_eventual
end ErdosSarkozySharp
