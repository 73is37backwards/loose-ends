module

public import problems.erdos_0983.lean.Lower
public import problems.erdos_0983.lean.ExceptionalBound
public import problems.erdos_0983.lean.PrimeBand
@[expose] public section

open Filter Real
open scoped Topology BigOperators
namespace Erdos983Intermediate
open Finset Param

theorem exists_cut_constants (C : ℝ) (hC : 0<C) :
    ∃ a z : ℝ, 0<a ∧ 2*a<1 ∧ 1≤z ∧ C+2*z*a < (1:ℝ)/10*log z := by
  let z := exp (10*(C+2))
  let a := min (1/8) (1/(4*z))
  have hz : 0<z := exp_pos _
  have hz1 : 1≤z := Real.one_le_exp (by linarith : 0 ≤ 10*(C+2))
  have ha : 0<a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1/8 := min_le_left _ _
  have ha2 : a ≤ 1/(4*z) := min_le_right _ _
  have ha3 : a*(4*z) ≤ 1 := (le_div_iff₀ (by positivity)).mp ha2
  have hlog : log z = 10*(C+2) := Real.log_exp _
  exact ⟨a,z,ha,by linarith,hz1,by rw [hlog]; nlinarith⟩

theorem exceptional_eventually_small {F : Filter ℕ} {N k : ℕ → ℕ}
    {α β C a z : ℝ} (ld : PublishedLD) (mm : PublishedMertens)
    (hN : Tendsto N F atTop)
    (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (ha : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 α))
    (hgrowth : ∀ᶠ i in F, (N i:ℝ)*exp (-C*L (N i)) ≤ (excess (N i) (k i):ℝ))
    (hβ : 1<β) (hr : α<rate β) (ha0 : 0<a) (ha1 : 2*a<1) (hz : 1≤z)
    (hchoice : C+2*z*a < (1:ℝ)/10*log z) :
    ∀ᶠ i in F, (exceptional (N i) (cut a (N i)) (cut (2*a) (N i))
      ⌊β*L (N i)⌋₊ (targetK (N i))).card ≤ excess (N i) (k i)/4 := by
  have h₁ := (cut_pow_normalized a C ha0 ha1 1).comp hN
  have h₂ := high_tail_small ld hN hk ha hβ hr
  have h₃ := (inv_cut_normalized a C ha0).comp hN
  have h₄ := (rankin_normalized a C ha0 mm).comp hN
  have h₅ := (small_omega_floor_normalized a C (1/10) z ha0 (by norm_num) hz hchoice mm).comp hN
  have hhalf : (0:ℝ) < 1/32 := by norm_num
  have hybig := (cut_large a ha0).comp hN
  have hBbig := (cut_large (2*a) (by positivity)).comp hN
  filter_upwards [h₁.eventually (gt_mem_nhds hhalf), h₂.eventually (gt_mem_nhds hhalf),
    h₃.eventually (gt_mem_nhds hhalf), h₄.eventually (gt_mem_nhds hhalf),
    h₅.eventually (gt_mem_nhds hhalf), hN.eventually_gt_atTop 0, hk, hgrowth,
    hybig.eventually_ge_atTop 2, hBbig.eventually_ge_atTop 1,
    hN.eventually (cut_invlog_small a ha0)] with i h1 h2 h3 h4 h5 hiN hik hig hyR hBR hv
  let n := N i
  let t := excess n (k i)
  let y := cut a n
  let B := cut (2*a) n
  let u := ⌊β*L n⌋₊
  let K := targetK n
  let v : ℝ := 1/log y
  let U : ℝ := exp (C*L n)
  let P1 := ∏ p ∈ y.primesLE, (1-(p:ℝ)^(v-1))⁻¹
  let P2 := ∏ p ∈ y.primesLE, (1+(z-1)/(p:ℝ))
  have ht : 0<t := excess_pos hik
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hnR : (0:ℝ)<n := by exact_mod_cast hiN
  change (2:ℝ) ≤ y at hyR
  change (1:ℝ) ≤ B at hBR
  have hypos : 0<y := by exact_mod_cast (show (0:ℝ) < y by linarith)
  have hBpos : 0<B := by exact_mod_cast (show (0:ℝ) < B by linarith)
  have hv0 : 0≤v := by
    have H : (1:ℝ)<y := by linarith
    have hlog : 0<log y := Real.log_pos H
    exact (one_div_pos.mpr hlog).le
  have hv1 : v<1 := by change v≤1/2 at hv; linarith
  have hUR : 0<U := exp_pos _
  have hNt : (n:ℝ) ≤ t*U := by
    change (n:ℝ)*exp (-C*L n) ≤ t at hig
    rw [show -C*L n = -(C*L n) by ring,Real.exp_neg] at hig
    rw [← div_eq_mul_inv] at hig
    exact (div_le_iff₀ hUR).mp hig
  have h1' : (B:ℝ)*U/n < 1/32 := by
    simpa [Function.comp_apply,n,B,U,pow_one] using h1
  have h2' : (tail β n:ℝ)/t < 1/32 := h2
  have h3' : U/y < 1/32 := h3
  have h4' : U*(B:ℝ)^(-v)*P1 < 1/32 := by
    simpa [Function.comp_apply,n,B,U,P1,v,y,neg_div] using h4
  have h5' : U*P2/z^(K+1) < 1/32 := by
    simpa [Function.comp_apply,n,U,P2,y,K,targetK] using h5
  have hterm1 : (B:ℝ) ≤ t/32 := by
    have H := (div_lt_iff₀ hnR).mp h1'
    have H' := H.le.trans (mul_le_mul_of_nonneg_left hNt (by norm_num : (0:ℝ)≤1/32))
    apply le_of_mul_le_mul_right _ hUR
    nlinarith
  have hterm2 : (tail β n:ℝ) ≤ t/32 := by
    have H := (div_lt_iff₀ htR).mp h2'
    linarith
  have hterm3 : (n:ℝ)/y ≤ t/32 := by
    have H := div_le_div_of_nonneg_right hNt (by positivity : 0≤(y:ℝ))
    have J := mul_le_mul_of_nonneg_left h3'.le htR.le
    rw [← mul_div_assoc] at J
    exact H.trans (by linarith)
  have hP1 : 0≤P1 := Finset.prod_nonneg (fun p hp =>
    (rankin_local (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 hv).1)
  have hterm4 : (n:ℝ)*((B:ℝ)^(-v)*P1) ≤ t/32 := by
    have H := mul_le_mul_of_nonneg_right hNt (show 0≤(B:ℝ)^(-v)*P1 by positivity)
    have J := mul_le_mul_of_nonneg_left h4'.le htR.le
    nlinarith
  have hP2 : 0≤P2 := Finset.prod_nonneg (fun p hp => by
    have hp0 : 0<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hz0 : 0≤z-1 := by linarith
    positivity)
  have hterm5 : (n:ℝ)*P2/z^(K+1) ≤ t/32 := by
    have H := mul_le_mul_of_nonneg_right hNt hP2
    have J := div_le_div_of_nonneg_right H (show 0≤z^(K+1) by positivity)
    have J' := mul_le_mul_of_nonneg_left h5'.le htR.le
    rw [← mul_div_assoc] at J'
    apply J.trans
    rw [mul_assoc]
    simpa [div_eq_mul_inv] using J'
  have H := exceptional_card_bound n y B u K hypos hBpos hv0 hv1 hz
  change ((exceptional n y B u K).card:ℝ) ≤
    B + tail β n + n/y + n*(B:ℝ)^(-v)*P1 + n*P2/z^(K+1) at H
  rw [mul_assoc (n:ℝ) ((B:ℝ)^(-v)) P1] at H
  have hfin : 4*((exceptional n y B u K).card:ℝ) ≤ t := by linarith
  have hnat : 4*(exceptional n y B u K).card ≤ t := by exact_mod_cast hfin
  change (exceptional n y B u K).card ≤ t/4
  omega

end Erdos983Intermediate

open Filter Real
open scoped Topology
namespace Erdos983Intermediate
open Param

theorem eventual_upper {F : Filter ℕ} {N k : ℕ→ℕ} {C c e : ℝ}
    (ld : PublishedLD) (mm : PublishedMertens)
    (hC : 0<C) (hc : 1≤c) (he : 0<e)
    (hN : Tendsto N F atTop)
    (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (ha : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 (rate c)))
    (hgrowth : ∀ᶠ i in F, (N i:ℝ)*exp (-C*L (N i)) ≤ (excess (N i) (k i):ℝ)) :
    ∀ᶠ i in F, (f (k i) (N i):ℝ)/L (N i) ≤ c+e := by
  obtain ⟨a,z,ha0,ha1,hz,hchoice⟩ := exists_cut_constants C hC
  let Q := c+e+1
  have hQ : 0<Q := by dsimp [Q]; linarith
  let t0 : ℕ→ℕ := fun n => ⌈(n:ℝ)*exp (-C*L n)⌉₊
  have ht0 : ∀ᶠ n : ℕ in atTop, (n:ℝ)*exp (-C*L n) ≤ t0 n :=
    Eventually.of_forall (fun n => Nat.le_ceil _)
  have hbu := budgets c e hc he
  have hh : ∀ᶠ n in atTop, 0<targetH c e n ∧ (targetH c e n:ℝ)≤Q*L n :=
    hbu.mono (fun _ h => ⟨h.1,h.2.2.2.2.2.2.1⟩)
  have hj : ∀ᶠ n in atTop, (targetJ c e n:ℝ)≤Q*L n :=
    hbu.mono (fun _ h => h.2.2.2.2.2.2.2.1)
  have hgate := density_size_gate C Q a hC hQ ha0 _ hh
  have htotal := density_total_gate C hC t0 ht0
  have hsingle := one_large_size_gate C Q a hQ ha0 ha1 t0 (targetJ c e) ht0 hj
  have hband := lb_primeband a ha0 prime_band_from_PNT
  have hbad := exceptional_eventually_small ld mm hN hk ha hgrowth
    (show 1<c+e/2 by linarith)
    (rate_strictMono hc (show 1≤c+e/2 by linarith) (show c<c+e/2 by linarith))
    ha0 ha1 hz hchoice
  have hL := L_tendsto.comp hN
  have hybig := (cut_large a ha0).comp hN
  have hBbig := (cut_large (2*a) (by positivity)).comp hN
  have hprimes := hN.eventually (prime_counting_loglog_lower (c+e))
  filter_upwards [hN.eventually hbu,hN.eventually hgate,hN.eventually htotal,
    hN.eventually hsingle,hN.eventually hband,hbad,hk,hgrowth,
    hL.eventually_gt_atTop 0,hybig.eventually_ge_atTop 1,hBbig.eventually_ge_atTop 1,hprimes] with
    i hbu' hgate' htotal' hsingle' hband' hbad' hk' hg' hL' hy' hB' hp'
  let n := N i
  let t := excess n (k i)
  have hT : t0 n≤t := Nat.ceil_le.mpr hg'
  have hT4 : t0 n/4≤t/4 := Nat.div_le_div_right hT
  have hy : 0<cut a n := by
    change (1:ℝ) ≤ cut a n at hy'
    exact_mod_cast (show (0:ℝ)<cut a n by linarith)
  have hB : 0<cut (2*a) n := by
    change (1:ℝ) ≤ cut (2*a) n at hB'
    exact_mod_cast (show (0:ℝ)<cut (2*a) n by linarith)
  obtain ⟨hhpos,hjpos,hbud,hhsq,hjbud,hj2,_,_,hrup⟩ := hbu'
  obtain ⟨hD,hM,hNN⟩ := hgate'
  obtain ⟨hm,hcap⟩ := htotal'
  have hsingle2 : targetJ c e n * (cut (2*a) n)^3 ≤ t/4 := hsingle'.trans hT4
  have hcap2 : (Nat.log 2 (4*n))^2*(4*n) ≤ (t/4)*den C n := by
    have H := hcap.trans (Nat.mul_le_mul_right (den C n) hT4)
    simpa [Nat.mul_comm] using H
  have hmp : 0<t/4 := hm.trans_le hT4
  have hrp : targetR c e n ≤ n.primeCounting := by
    exact_mod_cast hrup.trans hp'
  have hkEq : k i = n.primeCounting + t := by
    dsimp [t,excess,n]; omega
  have hsize : n.primeCounting + targetJ c e n * (cut (2*a) n)^3 + t/4+t/4 ≤ k i := by
    have ht3 : t/4+t/4+t/4≤t := by omega
    calc
      _ ≤ n.primeCounting + t/4+t/4+t/4 := by omega
      _ ≤ n.primeCounting+t := by omega
      _ = k i := hkEq.symm
  have hu : Universal (k i) n (targetR c e n) :=
    finite_upper hy hB hjpos hhpos hmp hD hjbud hj2 hbud hhsq hrp
      hbad' hsize hcap2 hM hNN (fun P hP _ => hband' P hP)
  have hfR : (f (k i) n:ℝ)≤(targetR c e n:ℝ) := by exact_mod_cast f_le hu
  change (f (k i) n:ℝ)/L n ≤ c+e
  change 0<L n at hL'
  exact (div_le_iff₀ hL').mpr (hfR.trans hrup)

theorem fixed_exponent {F : Filter ℕ} {N k : ℕ→ℕ} {C α : ℝ}
    (ld : PublishedLD) (mm : PublishedMertens)
    (hC : 0<C) (hα : 0≤α)
    (hN : Tendsto N F atTop)
    (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (hsmall : Tendsto (fun i => (k i:ℝ)/(N i:ℝ)) F (𝓝 0))
    (ha : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 α))
    (hgrowth : ∀ᶠ i in F, (N i:ℝ)*exp (-C*L (N i)) ≤ (excess (N i) (k i):ℝ)) :
    Tendsto (fun i => (f (k i) (N i):ℝ)/L (N i)) F (𝓝 (rateInverse α)) := by
  let c := rateInverse α
  obtain ⟨hc,hcRate⟩ := rateInverse_spec hα
  have hc' : 1≤c := hc
  change Tendsto _ F (𝓝 c)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases h : c=1
    · let β := (max l 0+1)/2
      have hb : 0<β := by dsimp [β]; positivity
      have hbl : l<β := by dsimp [β]; rw [h] at hl; have := le_max_left l (0:ℝ); linarith
      have hb' : β<1 := by
        dsimp [β]
        rw [h] at hl
        have hm : max l 0 < 1 := max_lt_iff.mpr ⟨hl,by norm_num⟩
        linarith
      exact (eventual_lower_beta hN hk hb (enough_normal_tail ld hN hsmall hb hb')).mono
        (fun _ hi => hbl.trans hi)
    · have hlt : 1<c := lt_of_le_of_ne hc' (Ne.symm h)
      let β := (max l 1+c)/2
      have hmax : max l 1<c := max_lt_iff.mpr ⟨hl,hlt⟩
      have hb : 1<β := by dsimp [β]; have := le_max_right l (1:ℝ); linarith
      have hb' : β<c := by dsimp [β]; linarith
      have hbl : l<β := by dsimp [β]; have := le_max_left l (1:ℝ); linarith
      have hr := rate_strictMono (show β∈Set.Ici (1:ℝ) from hb.le) hc' hb'
      rw [show rate c=α from hcRate] at hr
      exact (eventual_lower_beta hN hk (by linarith) (enough_high_tail ld hN hk ha hb hr)).mono
        (fun _ hi => hbl.trans hi)
  · intro u hu
    let e := (u-c)/2
    have he : 0<e := by dsimp [e]; linarith
    have ha' : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 (rate c)) := by
      rwa [show rate c=α from hcRate]
    exact (eventual_upper ld mm hC hc' he hN hk ha' hgrowth).mono
      (fun _ hi => hi.trans_lt (by dsimp [e]; linarith))

end Erdos983Intermediate
