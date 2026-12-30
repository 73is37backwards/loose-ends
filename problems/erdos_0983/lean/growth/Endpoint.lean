module
public import problems.erdos_0983.lean.growth.PolySubseq
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Filter Real
open scoped Topology

theorem universal_mono_card {k j n r:ℕ} (hkj:k≤j) (h:Universal k n r) : Universal j n r := by
  intro A hA hAc
  obtain ⟨B,hBA,hBc⟩ := exists_subset_card_eq (show k≤A.card by omega)
  obtain ⟨E,hEc,hEp,hE⟩ := h B (hBA.trans hA) hBc
  exact ⟨E,hEc,hEp,hE.trans_le (card_le_card (filter_subset_filter _ hBA))⟩

theorem f_antitone_card {k j n:ℕ} (hk:n.primeCounting<k) (hkj:k≤j) : f j n≤f k n :=
  f_le (universal_mono_card hkj (f_attains hk))

theorem excess_order_eventual {k j:ℕ→ℕ} {a b:ℝ}
    (hab:a<b) (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    (hj:∀ᶠ n in atTop,n.primeCounting<j n)
    (ha:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a))
    (hb:Tendsto (fun n=>log ((j n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 b)) :
    ∀ᶠ n in atTop,k n≤j n := by
  filter_upwards [hk,hj,ha.eventually_lt_const (show a<(a+b)/2 by linarith),
    hb.eventually (lt_mem_nhds (show (a+b)/2<b by linarith)),X_tendsto.eventually_gt_atTop 0] with n hk hj ha hb hx
  have H := (div_lt_div_iff_of_pos_right hx).mp (ha.trans hb)
  have J := Real.log_lt_log_iff (by exact_mod_cast Nat.sub_pos_of_lt hk) (by exact_mod_cast Nat.sub_pos_of_lt hj) |>.mp H
  have J' : k n-n.primeCounting<j n-n.primeCounting := by exact_mod_cast J
  omega

theorem half_lower_from_above (hmert:Param.PublishedTwoSidedMertens) {k:ℕ→ℕ}
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 (1/2)))
    {b:ℝ} (hb:b<1/6) :
    ∀ᶠ n in atTop,b<log (f (k n) n:ℝ)/X n := by
  let a : ℝ := (1/2+min (3/4) (2/3-b))/2
  have ha : 1/2<a := by dsimp [a]; have := lt_min (show (1:ℝ)/2<3/4 by norm_num) (show (1:ℝ)/2<2/3-b by linarith); linarith
  have ha1 : a<1 := by dsimp [a]; linarith [min_le_left (3/4:ℝ) (2/3-b)]
  have hra : b<polyRate a 3 := by
    unfold polyRate
    norm_num
    dsimp [a]
    linarith [min_le_right (3/4:ℝ) (2/3-b)]
  have hrate := hra.trans_le (wideRate_le_exponent ha.le (by norm_num:3≤3))
  let j := fun n=>n.primeCounting+sampleY (a*X n)
  obtain ⟨hj,htj⟩ := poly_positive_filler (show 0<a by linarith) ha1
  have H := erdos_983_polynomial_exact hmert j ha ha1 hj htj
  have hp := wideExponent_pos ha.le ha1
  filter_upwards [excess_order_eventual ha (hk.mono (fun _ H=>H.1)) (hj.mono (fun _ H=>H.1)) hta htj,
    H.eventually (lt_mem_nhds hrate),H.eventually (lt_mem_nhds hp),
    hk,hj,X_tendsto.eventually_gt_atTop 0] with n hkj hb' hp' hk hj hx
  have hmono := f_antitone_card hk.1 hkj
  have hpos : 0<f (j n) n := by
    by_contra! h
    have hh : f (j n) n=0 := by omega
    rw [hh] at hp'
    norm_num at hp'
  have hc : (f (j n) n:ℝ)≤f (k n) n := by exact_mod_cast hmono
  exact hb'.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hpos) hc) hx.le)

theorem half_upper_from_below {k:ℕ→ℕ}
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 (1/2)))
    (hbelow:∀ {a:ℝ},7/15<a→a<1/2→∀ (j:ℕ→ℕ),
      (∀ᶠ n in atTop,n.primeCounting<j n ∧ j n≤n)→
      Tendsto (fun n=>log ((j n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a)→
      ∀ {b:ℝ},2/3-a<b→∀ᶠ n in atTop,log (f (j n) n:ℝ)/X n<b)
    {b:ℝ} (hb:1/6<b) :
    ∀ᶠ n in atTop,log (f (k n) n:ℝ)/X n<b := by
  let a : ℝ := (1/2+max (7/15) (2/3-b))/2
  have ha : 7/15<a := by dsimp [a]; linarith [le_max_left (7/15:ℝ) (2/3-b)]
  have ha1 : a<1/2 := by dsimp [a]; have := max_lt (show (7:ℝ)/15<1/2 by norm_num) (show (2:ℝ)/3-b<1/2 by linarith); linarith
  have hra : 2/3-a<b := by dsimp [a]; linarith [le_max_right (7/15:ℝ) (2/3-b)]
  let j := fun n=>n.primeCounting+sampleY (a*X n)
  obtain ⟨hj,htj⟩ := poly_positive_filler (show 0<a by linarith) (show a<1 by linarith)
  filter_upwards [excess_order_eventual ha1 (hj.mono (fun _ H=>H.1)) (hk.mono (fun _ H=>H.1)) htj hta,
    hbelow ha ha1 j hj htj hra,hj,X_tendsto.eventually_gt_atTop 0] with n hjk h hj hx
  have hmono := f_antitone_card hj.1 hjk
  by_cases h0:f (k n) n=0
  · simp [h0]; linarith
  · have hpos : (0:ℝ)<f (k n) n := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact (div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hmono)) hx.le).trans_lt h

#print axioms f_antitone_card
#print axioms half_lower_from_above
#print axioms half_upper_from_below
end Erdos983Intermediate.Growth
