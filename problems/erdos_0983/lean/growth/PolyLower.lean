module
public import problems.erdos_0983.lean.growth.HypergraphLower
public import problems.erdos_0983.lean.growth.GrowthScalar
public import problems.erdos_0983.lean.PrimeBand
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

noncomputable def polyCut (d n : ℕ) : ℕ := ⌊exp ((1/(d:ℝ))*X n)⌋₊
noncomputable def polyP (d n : ℕ) : Finset ℕ := (polyCut d n).primesLE

 theorem poly_cut_limits (d : ℕ) (hd : 1≤d) :
    Tendsto (polyCut d) atTop atTop ∧
    (∀ᶠ n in atTop, 0<(polyP d n).card ∧
      (1/(d:ℝ))*X n - L n - log (20/9:ℝ) ≤ log ((polyP d n).card:ℝ) ∧
      log ((polyP d n).card:ℝ) ≤ (1/(d:ℝ))*X n) := by
  let c : ℝ := 1/(d:ℝ)
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have hc : 0<c := by dsimp [c]; positivity
  have hc1 : c≤1 := by dsimp [c]; exact div_le_one_of_le₀ hdR (by positivity)
  have hscale := X_tendsto.const_mul_atTop hc
  have hraw := Real.tendsto_exp_atTop.comp hscale
  have hcut : Tendsto (polyCut d) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [hraw.eventually_ge_atTop (A:ℝ)] with n hn
    exact Nat.le_floor hn
  refine ⟨hcut,?_⟩
  filter_upwards [hcut.eventually_ge_atTop 8,hcut.eventually Param.pnt_tenth_bounds,
    Phase.floor_exp_lower (fun n => c*X n) hscale,
    X_tendsto.eventually_gt_atTop 0] with n h8 hp hlo hx
  let p := polyCut d n
  let M := (polyP d n).card
  have hM : M=p.primeCounting := by simp [M,p,polyP,Nat.primesLE_card_eq_primeCounting]
  change (9/10:ℝ)*p≤(p.primeCounting:ℝ)*log p ∧ (p.primeCounting:ℝ)*log p≤(11/10:ℝ)*p at hp
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hp8 : (8:ℝ)≤p := by exact_mod_cast h8
  have hp1 : 1<(p:ℝ) := by linarith
  have hplog : 0<log (p:ℝ) := Real.log_pos hp1
  have hM0 : 0<(M:ℝ) := by
    rw [hM]
    by_contra! h
    have H := mul_nonpos_of_nonpos_of_nonneg h hplog.le
    nlinarith [hp.1]
  have hup : (p:ℝ)≤exp (c*X n) := Nat.floor_le (exp_nonneg _)
  have hlogup : log (p:ℝ)≤c*X n := by simpa using Real.log_le_log hp0 hup
  have hloglo : c*X n-log 2≤log (p:ℝ) := by
    have H := Real.log_le_log (show 0<exp (c*X n)/2 by positivity) hlo
    rw [Real.log_div (exp_pos _).ne' (by norm_num),Real.log_exp] at H
    exact H
  have hplogX : log (p:ℝ)≤X n := hlogup.trans (by nlinarith only [hc1,hx,mul_nonneg (sub_nonneg.mpr hc1) hx.le])
  have hll : log (log (p:ℝ))≤L n := Real.log_le_log hplog hplogX
  have hLow := Real.log_le_log (show 0<(9/10:ℝ)*p by positivity) hp.1
  rw [Real.log_mul (by norm_num) hp0.ne',←hM,Real.log_mul hM0.ne' hplog.ne'] at hLow
  have hconst : log (9/10:ℝ)-log 2 = -log (20/9:ℝ) := by
    rw [←Real.log_div (by norm_num) (by norm_num),←Real.log_inv]
    norm_num
  have hMle : M≤p := by
    have H := Finset.card_le_card (show polyP d n ⊆ Icc 1 p from by
      intro a ha
      have J := Nat.mem_primesLE.mp ha
      exact Finset.mem_Icc.mpr ⟨J.2.pos,J.1⟩)
    simpa [M,Nat.card_Icc] using H
  refine ⟨by exact_mod_cast hM0,?_,?_⟩
  · change c*X n-L n-log (20/9:ℝ)≤log (M:ℝ)
    linarith
  · change log (M:ℝ)≤c*X n
    exact (Real.log_le_log hM0 (by exact_mod_cast hMle)).trans hlogup

 theorem poly_prime_logs (d : ℕ) (hd : 1≤d) :
    Tendsto (fun n => log ((polyP d n).card:ℝ)/X n) atTop (𝓝 (1/(d:ℝ))) := by
  have hL : Tendsto (fun n => L n/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hC : Tendsto (fun n => log (20/9:ℝ)/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hlo : Tendsto (fun n => 1/(d:ℝ)-L n/X n-log (20/9:ℝ)/X n) atTop (𝓝 (1/(d:ℝ))) := by
    simpa using (tendsto_const_nhds.sub hL).sub hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [(poly_cut_limits d hd).2,X_tendsto.eventually_gt_atTop 0] with n h hx
    have H := div_le_div_of_nonneg_right h.2.1 hx.le
    convert H using 1
    field_simp [hx.ne']
  · filter_upwards [(poly_cut_limits d hd).2,X_tendsto.eventually_gt_atTop 0] with n h hx
    apply (div_le_iff₀ hx).mpr
    exact h.2.2

 theorem poly_prime_top (d : ℕ) (hd : 1≤d) :
    Tendsto (fun n => (polyP d n).card) atTop atTop := by
  simpa [polyP,Nat.primesLE_card_eq_primeCounting,Function.comp_def] using
    Nat.tendsto_primeCounting.comp (poly_cut_limits d hd).1

 theorem poly_edges_logs (d : ℕ) (hd : 1≤d) :
    Tendsto (fun n => log (((polyP d n).powersetCard d).card:ℝ)/X n) atTop (𝓝 1) := by
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  let C := (d:ℝ)*log 2+log (d.factorial:ℝ)
  have hM := poly_prime_logs d hd
  have hC : Tendsto (fun n => C/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hMul : Tendsto (fun n => (d:ℝ)*(log ((polyP d n).card:ℝ)/X n)) atTop (𝓝 1) := by
    convert tendsto_const_nhds.mul hM using 1
    field_simp [hdR.ne']
  have hLo : Tendsto (fun n => (d:ℝ)*(log ((polyP d n).card:ℝ)/X n)-C/X n) atTop (𝓝 1) := by
    simpa using hMul.sub hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hMul ?_ ?_
  · filter_upwards [(poly_prime_top d hd).eventually_ge_atTop (2*d), X_tendsto.eventually_gt_atTop 0] with n hn hx
    let M := (polyP d n).card
    let N := M.choose d
    have hMd : d≤M := by omega
    have hM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hN : 0<(N:ℝ) := by exact_mod_cast Nat.choose_pos hMd
    have hFac : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hsub : (M:ℝ)/2 ≤ ((M+1-d:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : d≤M+1),Nat.cast_add,Nat.cast_one]
      have H : 2*(d:ℝ)≤M := by exact_mod_cast hn
      linarith
    have H := Nat.pow_le_choose (α:=ℝ) d M
    have H' : (M:ℝ)/2>0 := by positivity
    have hp : (M:ℝ)/2 ≤ ((M+1-d:ℕ):ℝ) := hsub
    have HH : ((M:ℝ)/2)^d/(d.factorial:ℝ) ≤ (N:ℝ) := by
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp d) hFac.le).trans H
    have Hlog := Real.log_le_log (show 0<((M:ℝ)/2)^d/(d.factorial:ℝ) by positivity) HH
    rw [Real.log_div (pow_ne_zero _ H'.ne') hFac.ne', Real.log_pow,Real.log_div hM.ne' (by norm_num)] at Hlog
    simp only [Finset.card_powersetCard]
    change (d:ℝ)*(log (M:ℝ)/X n)-C/X n≤log (N:ℝ)/X n
    rw [←mul_div_assoc,←sub_div]
    apply div_le_div_of_nonneg_right _ hx.le
    dsimp [C]
    linarith
  · filter_upwards [(poly_prime_top d hd).eventually_ge_atTop d,X_tendsto.eventually_gt_atTop 0] with n hn hx
    let M := (polyP d n).card
    have hM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hN : 0<(M.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hn
    have H : (M.choose d:ℝ)≤(M:ℝ)^d := by exact_mod_cast Nat.choose_le_pow M d
    have Hlog := Real.log_le_log hN H
    rw [Real.log_pow] at Hlog
    simp only [Finset.card_powersetCard]
    change log (M.choose d:ℝ)/X n≤(d:ℝ)*(log (M:ℝ)/X n)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right Hlog hx.le

 theorem poly_edges_support (d : ℕ) (hd : 1≤d) :
    ∀ᶠ n in atTop, polyP d n ⊆ n.primesLE ∧
      ∀ e∈(polyP d n).powersetCard d, e⊆polyP d n ∧ e.card=d ∧ (∏ p∈e,p)≤n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),X_tendsto.eventually_ge_atTop 0] with n hn hx
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have hd0 : (0:ℝ)<d := by linarith
  let p := polyCut d n
  have hp : (p:ℝ)≤exp ((1/(d:ℝ))*X n) := Nat.floor_le (exp_nonneg _)
  have hpn : p≤n := by
    have H : (1/(d:ℝ))*X n≤X n := mul_le_of_le_one_left hx (div_le_one_of_le₀ hdR hd0.le)
    have J := hp.trans (Real.exp_le_exp.mpr H)
    rw [show X n=log (n:ℝ) from rfl,Real.exp_log (by positivity : 0<(n:ℝ))] at J
    exact_mod_cast J
  have hpPow : p^d≤n := by
    have HH := pow_le_pow_left₀ (by positivity : 0≤(p:ℝ)) hp d
    rw [←Real.exp_nat_mul,show (d:ℝ)*(1/(d:ℝ)*X n)=X n by field_simp [hd0.ne'],show X n=log (n:ℝ) from rfl,Real.exp_log (by positivity : 0<(n:ℝ))] at HH
    exact_mod_cast HH
  refine ⟨?_,?_⟩
  · intro a ha
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp ha).1.trans hpn,(Nat.mem_primesLE.mp ha).2⟩
  · intro e he
    obtain ⟨heS,heC⟩ := Finset.mem_powersetCard.mp he
    refine ⟨heS,heC,?_⟩
    have H := Finset.prod_le_pow_card e (fun x=>x) p (fun x hx=> (Nat.mem_primesLE.mp (heS hx)).1)
    rw [heC] at H
    exact H.trans hpPow

 theorem floor_exp_scale_logs (b : ℝ) (hb : 0<b) :
    Tendsto (fun n => log (⌊exp (b*X n)⌋₊:ℕ)/X n) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, 0<⌊exp (b*X n)⌋₊) := by
  have hscale := X_tendsto.const_mul_atTop hb
  have hpos : ∀ᶠ n in atTop, 0<⌊exp (b*X n)⌋₊ := by
    filter_upwards [(Real.tendsto_exp_atTop.comp hscale).eventually_ge_atTop 2] with n hn
    change 2≤exp (b*X n) at hn
    have H : 1≤⌊exp (b*X n)⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    omega
  refine ⟨?_,hpos⟩
  have hC : Tendsto (fun n => log 2/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hLo : Tendsto (fun n => b-log 2/X n) atTop (𝓝 b) := by simpa using tendsto_const_nhds.sub hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds ?_ ?_
  · filter_upwards [Phase.floor_exp_log_lower (fun n=>b*X n) hscale,X_tendsto.eventually_gt_atTop 0] with n h hx
    apply (le_div_iff₀ hx).mpr
    have H : (b-log 2/X n)*X n=b*X n-log 2 := by field_simp [hx.ne']
    rw [H]
    exact h
  · filter_upwards [hpos,X_tendsto.eventually_gt_atTop 0] with n hn hx
    apply (div_le_iff₀ hx).mpr
    have H := Real.log_le_log (show (0:ℝ)<(⌊exp (b*X n)⌋₊:ℕ) by exact_mod_cast hn) (Nat.floor_le (exp_nonneg (b*X n)))
    simpa using H

 theorem poly_sum_logs {t : ℕ→ℕ} {a : ℝ} {d : ℕ} (hd:1≤d)
    (hta : Tendsto (fun n => log (t n:ℝ)/X n) atTop (𝓝 a))
    (ht0 : ∀ᶠ n in atTop, 0<t n) (ha : 1/(d:ℝ)<a) :
    Tendsto (fun n => log ((t n+(polyP d n).card:ℕ):ℝ)/X n) atTop (𝓝 a) := by
  have hM := poly_prime_logs d hd
  let c := (a+1/(d:ℝ))/2
  have hc1 : 1/(d:ℝ)<c := by dsimp [c]; linarith
  have hc2 : c<a := by dsimp [c]; linarith
  have hC : Tendsto (fun n => log 2/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hHi : Tendsto (fun n => log (t n:ℝ)/X n+log 2/X n) atTop (𝓝 a) := by simpa using hta.add hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hta hHi ?_ ?_
  · filter_upwards [ht0,X_tendsto.eventually_gt_atTop 0] with n ht hx
    apply div_le_div_of_nonneg_right _ hx.le
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [show (0:ℝ)≤(polyP d n).card by positivity]
  · filter_upwards [ht0,X_tendsto.eventually_gt_atTop 0,hM.eventually_lt_const hc1,hta.eventually_const_lt hc2,
      (poly_cut_limits d hd).2] with n ht hx hM' ht' hMpos
    have htR : 0<(t n:ℝ) := by exact_mod_cast ht
    have hMR : 0<((polyP d n).card:ℝ) := by exact_mod_cast hMpos.1
    have hm : log ((polyP d n).card:ℝ)≤log (t n:ℝ) := (div_le_div_iff_of_pos_right hx).mp (hM'.trans ht').le
    have hMt := (Real.log_le_log_iff hMR htR).mp hm
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ hx.le
    have H := Real.log_le_log (show 0<((t n+(polyP d n).card:ℕ):ℝ) by positivity)
      (show ((t n+(polyP d n).card:ℕ):ℝ)≤2*(t n:ℝ) by push_cast; linarith)
    rw [Real.log_mul (by norm_num) htR.ne'] at H
    linarith

 theorem polynomial_degree_lower {t : ℕ→ℕ} {a b : ℝ} {d : ℕ}
    (hd : 3≤d) (haD : 1/(d:ℝ)<a) (ha1 : a<1)
    (ht0 : ∀ᶠ n in atTop, 0<t n)
    (hta : Tendsto (fun n => log (t n:ℝ)/X n) atTop (𝓝 a))
    (hb : 0<b) (hb' : b<(1-a-1/(d:ℝ))/((d:ℝ)-2)) :
    ∀ᶠ n in atTop, b<log (f (n.primeCounting+t n) n:ℝ)/X n := by
  have hd1 : 1≤d := by omega
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have hd2 : 0<(d:ℝ)-2 := by linarith
  let b' := (b+(1-a-1/(d:ℝ))/((d:ℝ)-2))/2
  have hbB : b<b' := by dsimp [b']; linarith
  have hB : 0<b' := hb.trans hbB
  have hB' : b'<(1-a-1/(d:ℝ))/((d:ℝ)-2) := by dsimp [b']; linarith
  have hmargin : a+1/(d:ℝ)+((d:ℝ)-2)*b'-1<0 := by
    have H := (lt_div_iff₀ hd2).mp hB'
    linarith
  let M := fun n => (polyP d n).card
  let N := fun n => ((polyP d n).powersetCard d).card
  let T := fun n => t n+M n
  let r := fun n => ⌊exp (b'*X n)⌋₊
  have hM := poly_prime_logs d hd1
  have hN := poly_edges_logs d hd1
  have hT := poly_sum_logs hd1 hta ht0 haD
  obtain ⟨hr,hr0⟩ := floor_exp_scale_logs b' hB
  change Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 b') at hr
  change (∀ᶠ n in atTop, 0<r n) at hr0
  let g := a+1/(d:ℝ)+((d:ℝ)-2)*b'-1
  have hg : g<0 := hmargin
  let C := 2-log (d.factorial:ℝ)
  have hC : Tendsto (fun n => C/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop X_tendsto
  have hAll : Tendsto (fun n => C/X n+log (T n:ℝ)/X n+log (M n:ℝ)/X n+
      ((d:ℝ)-2)*(log (r n:ℝ)/X n)-log (N n:ℝ)/X n) atTop (𝓝 g) := by
    simpa [g,T,M,N] using (((hC.add hT).add hM).add (tendsto_const_nhds.mul hr)).sub hN
  have hTlt : a<(a+1)/2 := by linarith
  have hNgt : (a+1)/2<1 := by linarith
  filter_upwards [ht0,hr0,(poly_prime_top d hd1).eventually_ge_atTop d,poly_edges_support d hd1,
    X_tendsto.eventually_ge_atTop (max 1 (2*log 2/(-g))),hAll.eventually_lt_const (show g<g/2 by linarith),
    hT.eventually_lt_const hTlt,hN.eventually_const_lt hNgt,hr.eventually_const_lt hbB] with n ht hrpos hMn he hn hAll' hT' hN' hr'
  have hx : 0<X n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hn)
  have hx2 : 2*log 2/(-g)≤X n := (le_max_right _ _).trans hn
  have hMpos : 0<M n := by dsimp [M]; omega
  have hNpos : 0<N n := by simpa [N,Finset.card_powersetCard] using Nat.choose_pos hMn
  have hMr : 0<(M n:ℝ) := by exact_mod_cast hMpos
  have hNr : 0<(N n:ℝ) := by exact_mod_cast hNpos
  have hTr : 0<(T n:ℝ) := by dsimp [T]; positivity
  have hrr : 0<(r n:ℝ) := by exact_mod_cast hrpos
  have hfac : 0<(d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hTN : T n≤N n := by
    apply le_of_lt
    have hh : log (T n:ℝ)/X n<log (N n:ℝ)/X n := hT'.trans hN'
    have hh' := (div_lt_div_iff_of_pos_right hx).mp hh
    exact_mod_cast (Real.log_lt_log_iff hTr hNr).mp hh'
  have hbudget : (exp 1)^2 * (T n:ℝ) * (M n:ℝ) * (r n:ℝ)^(d-2) / ((d.factorial:ℝ)*(N n:ℝ)) ≤ 1/2 := by
    apply (Real.log_le_log_iff (by positivity) (by norm_num : (0:ℝ)<1/2)).mp
    rw [Real.log_div (by positivity) (by positivity : (d.factorial:ℝ)*(N n:ℝ)≠0),
      Real.log_mul (by positivity) (pow_ne_zero _ hrr.ne'),Real.log_mul (by positivity) hMr.ne',
      Real.log_mul (by positivity) hTr.ne', Real.log_pow,Real.log_pow,Real.log_exp,
      Real.log_mul hfac.ne' hNr.ne',Real.log_div (by norm_num) (by norm_num),Real.log_one]
    rw [Nat.cast_sub (by omega : 2≤d)]
    norm_num
    have H : C+log (T n:ℝ)+log (M n:ℝ)+((d:ℝ)-2)*log (r n:ℝ)-log (N n:ℝ)<g/2*X n := by
      rw [←mul_div_assoc,←add_div,←add_div,←add_div,←sub_div] at hAll'
      exact (div_lt_iff₀ hx).mp hAll'
    have hh := (div_le_iff₀ (show 0< -g by linarith)).mp hx2
    dsimp [C] at H
    linarith
  have hf := hypergraph_product_lower (t:=t n) (r:=r n) ht (show 2≤d by omega) (polyP d n)
    ((polyP d n).powersetCard d) he.1 he.2 hNpos hTN hbudget
  have hfr : (r n:ℝ)<f (n.primeCounting+t n) n := by exact_mod_cast hf
  have hlog := Real.log_lt_log hrr hfr
  exact hr'.trans (div_lt_div_of_pos_right hlog hx)

#print axioms poly_prime_logs
#print axioms poly_edges_logs
#print axioms poly_edges_support
#print axioms polynomial_degree_lower
end Erdos983Intermediate.Growth
