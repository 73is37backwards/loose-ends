module

public import problems.tenenbaum_occupancy_full_support.lean.TwoPrimeCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshEstimates
public import Mathlib.Tactic

@[expose] public section

open Set Filter Occupancy
open scoped BigOperators
namespace OccupancySupport
noncomputable section

/-- Fixed-width logarithmic prime intervals are eventually nonempty under the
same quantitative reciprocal Mertens theorem used in the continuity proof. -/
theorem eventual_log_prime_interval (hM:MertensRecipQuant) (d:ℝ) (hd:0 < d) :
    ∃ T:ℝ, 0 < T ∧ ∀ u≥T,∃ p:ℕ,p.Prime ∧ u < Real.log p ∧ Real.log p≤u+d := by
  obtain ⟨C,K,hK,hM⟩ := hM
  let T := max (Real.log 2) (max 1 (max d (4*K/d+1)))
  have ht1 : 1≤T := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨T,by linarith,?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  have hulog : Real.log 2≤u := (le_max_left _ _).trans hu
  have hud : d≤u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have huK : 4*K/d+1≤u := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hKlt : 4*K<d*u := by
    have H := (div_lt_iff₀ hd).mp (show 4*K/d<u by linarith)
    linarith
  have hlog : d/(u+d)≤Real.log (u+d)-Real.log u := by
    have H := Real.log_le_sub_one_of_pos (div_pos hu0 (by positivity : 0 < u+d))
    rw [Real.log_div hu0.ne' (by positivity : (u+d)≠0)] at H
    have hh : u/(u+d)-1= -d/(u+d) := by field_simp; ring
    rw [hh,neg_div] at H
    linarith
  have hsmall : 2*K/u^2 < d/(u+d) := by
    have h1 : 2*K/u^2<d/(2*u) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := mul_lt_mul_of_pos_right hKlt hu0
      nlinarith
    exact h1.trans_le (div_le_div_of_nonneg_left hd.le (by positivity) (by linarith))
  have H := recip_interval_error_quant C K u (u+d) hK hu0 (by linarith)
    (hM u hulog) (hM _ (by linarith))
  have hsum : 0 < primeRecipLog (u+d)-primeRecipLog u := by linarith [(abs_le.mp H).1]
  rw [primeRecipLog_sub u (u+d) (by linarith)] at hsum
  obtain ⟨p,hp⟩ : ∃ p,p∈(logPrimes (u+d)).filter (fun p:ℕ=>u < Real.log p) := by
    by_contra! h
    have he : (logPrimes (u+d)).filter (fun p:ℕ=>u < Real.log p)=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr h
    rw [he,Finset.sum_empty] at hsum
    linarith
  have hp1 := Finset.mem_filter.mp hp
  have hp2 := mem_logPrimes.mp hp1.1
  exact ⟨p,hp2.1,hp1.2,hp2.2⟩

theorem finite_core_dense (hM:MertensRecipQuant) (z ε:ℝ)
    (hz:0 < z) (hz1:z < 1) (hε:0 < ε) (R:ℕ) :
    ∃ p q k:ℕ,p.Prime ∧ q.Prime ∧ R < p ∧ p < q ∧ 0 < k ∧
      |occupancy (p^k*q^k)-z|<ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2/z))
  have hk0 : 0 < k := by
    have H : (1:ℝ)<k := (le_max_left _ _).trans_lt hk
    exact_mod_cast (show 0<(k:ℝ) by linarith)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk0
  have hkz : 2<z*((k:ℝ)+1) := by
    have H := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hk)
    nlinarith
  have hbase : 2*(k:ℝ)+1<z*((k:ℝ)+1)^2 := by
    nlinarith [mul_lt_mul_of_pos_right hkz (show 0<(k:ℝ)+1 by positivity)]
  let δ : ℝ := (z*((k:ℝ)+1)^2-(2*(k:ℝ)+1))/(k:ℝ)^2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbase) (by positivity)
  have hδ1 : δ < 1 := by
    unfold δ
    apply (div_lt_one (by positivity)).mpr
    nlinarith [mul_lt_mul_of_pos_right hz1 (show 0<((k:ℝ)+1)^2 by positivity)]
  let a := min ((1-δ)/2) (ε/2)
  have ha : 0 < a := by dsimp [a]; exact lt_min (by linarith) (by positivity)
  have haδ : δ+a<1 := by dsimp [a]; linarith [min_le_left ((1-δ)/2) (ε/2)]
  have haε : a<ε := by dsimp [a]; linarith [min_le_right ((1-δ)/2) (ε/2)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T1,_,hT1⟩ := eventual_log_prime_interval hM 1 (by norm_num)
  obtain ⟨T2,_,hT2⟩ := eventual_log_prime_interval hM (a*Real.log 2) (mul_pos ha hlog)
  let U := max T1 (max T2 (max (Real.log (R+1:ℕ)) (((k:ℝ)+1)*Real.log 2)))
  obtain ⟨p,hp,hpU,_⟩ := hT1 U (le_max_left _ _)
  have hpR : R < p := by
    have H : Real.log (R+1:ℕ)<Real.log p := lt_of_le_of_lt
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hpU
    have hh := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hp.pos)).mp H
    push_cast at hh
    exact_mod_cast (show (R:ℝ)<p by linarith)
  have hpbig : (k:ℝ)+1 < Real.logb 2 p := by
    unfold Real.logb
    apply (lt_div_iff₀ hlog).mpr
    exact lt_of_le_of_lt
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hpU
  have hU2 : T2≤Real.log p+δ*Real.log 2 := by
    have H : T2≤U := (le_max_left _ _).trans (le_max_right _ _)
    linarith [mul_nonneg hδ.le hlog.le]
  obtain ⟨q,hq,hqlo,hqhi⟩ := hT2 (Real.log p+δ*Real.log 2) hU2
  let Δ := Real.logb 2 q-Real.logb 2 p
  have hΔ : δ<Δ := by
    unfold Δ Real.logb
    rw [←sub_div]
    exact (lt_div_iff₀ hlog).mpr (by linarith)
  have hΔhi : Δ≤δ+a := by
    unfold Δ Real.logb
    rw [←sub_div]
    exact (div_le_iff₀ hlog).mpr (by nlinarith)
  have hΔ0 : 0≤Δ := (hδ.trans hΔ).le
  have hΔ1 : Δ≤1 := (hΔhi.trans_lt haδ).le
  have hpq : p < q := by
    have H : Real.log p<Real.log q := by linarith [mul_pos hδ hlog]
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)).mp H
  have hgap : (k:ℝ)*Δ+1 < Real.logb 2 p := by
    have H := mul_le_of_le_one_right hkR.le hΔ1
    linarith
  refine ⟨p,q,k,hp,hq,hpR,hpq,hk0,?_⟩
  have hf := two_prime_occupancy p q k hp hq hpq.ne hΔ0 hΔ1 hgap
  change occupancy (p^k*q^k)=((2*(k:ℝ)+1)+(k:ℝ)^2*Δ)/((k:ℝ)+1)^2 at hf
  have htarget : z=((2*(k:ℝ)+1)+(k:ℝ)^2*δ)/((k:ℝ)+1)^2 := by
    unfold δ
    field_simp [hkR.ne']
    ring
  have hdiff : occupancy (p^k*q^k)-z = (k:ℝ)^2*(Δ-δ)/((k:ℝ)+1)^2 := by
    rw [hf]
    nth_rw 1 [htarget]
    ring
  rw [hdiff,abs_of_nonneg (by positivity : 0≤(k:ℝ)^2*(Δ-δ)/((k:ℝ)+1)^2)]
  apply (div_lt_iff₀ (by positivity)).mpr
  have H1 := mul_le_mul_of_nonneg_left (show Δ-δ≤a by linarith) (sq_nonneg (k:ℝ))
  have H2 := mul_le_mul_of_nonneg_right (show (k:ℝ)^2≤((k:ℝ)+1)^2 by nlinarith) ha.le
  have H3 := mul_lt_mul_of_pos_left haε (show 0<((k:ℝ)+1)^2 by positivity)
  linarith
end
end OccupancySupport

