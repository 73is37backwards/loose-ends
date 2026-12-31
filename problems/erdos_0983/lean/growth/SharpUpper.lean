module
public import problems.erdos_0983.lean.growth.SharpNumeric
public import problems.erdos_0983.lean.growth.SharpScalar
public import problems.erdos_0983.lean.growth.SharpFinite
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators
theorem growth_sharp_upper_eventual_of_graph {S Y : ℕ→ℝ} {t : ℕ→ℕ} {a C c : ℝ}
    (ha : 1/2<a) (hC : 1/4<C) (hc : 0<c)
    (hS : Tendsto S atTop atTop) (hH : Tendsto (H S) atTop atTop)
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hsmall : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hY : Tendsto Y atTop atTop) (hYH : Tendsto (fun n=>Y n/H S n) atTop (𝓝 C))
    (hLH : ∀ᶠ n in atTop,c*L n≤H S n) (hYL : ∀ᶠ n in atTop,a*L n≤Y n)
    (ht : ∀ᶠ n in atTop,(t n:ℝ)=exp (X n-S n))
    (hmert : Param.PublishedTwoSidedMertens)
    (hgraph : ∀ d l y r : ℕ, 0<l → 8*(4*l+2)*y≤r → 4*l+2≤y → TwoGraphConclusion d l y r) :
    ∃ R0:ℕ, 0<R0 ∧ ∀ᶠ n in atTop, f (n.primeCounting+t n) n≤R0*sampleY (Y n) := by
  have hC0 : 0<C := by linarith
  have hsq : 1/2<sqrt C := by
    have H := Real.sq_sqrt hC0.le
    nlinarith [Real.sqrt_nonneg C]
  let δ := (2*sqrt C-1)/8
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδC : 2*(2*δ)<2*sqrt C-1 := by dsimp [δ]; linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (8/δ)
  have hld : 8<δ*(l:ℝ) := by
    have := (div_lt_iff₀ hδ).mp hl
    linarith only [this]
  have hlpos : 0<l := by
    by_contra! h
    have : l=0 := by omega
    norm_num [this] at hld
  let M := 4*l+2
  let R0 := 8*M
  have hR0 : 0<R0 := by dsimp [R0,M]; omega
  refine ⟨R0,hR0,?_⟩
  let y := fun n=>sampleY (Y n)
  let K := fun n=> sampleK n (y n)
  let u := fun n=>⌈2*Phase.R (S n) (L n)⌉₊
  obtain ⟨hy,hYL',hKratio,hyS,hRratio,hKtop⟩ :=
    upper_sample_scales (show 0<C by linarith) hc hY hYH hH hS hsmall hLH
  have hcap := upper_sample_omega_cap ha (show 0<C by linarith) hY hYH hH hS hSL hYL
  have hu : ∀ᶠ n in atTop,(1+(1/2:ℝ)/2)*Phase.R (S n) (Phase.L n)≤((u n+1:ℕ):ℝ) := by
    filter_upwards [hS.eventually_gt_atTop 0,hSL.eventually_gt_atTop 1] with n hs hsl
    have H : 0≤Phase.R (S n) (L n) := div_nonneg hs.le (Real.log_pos hsl).le
    have J := Nat.le_ceil (2*Phase.R (S n) (L n))
    change 2*Phase.R (S n) (L n)≤(u n:ℝ) at J
    change _*Phase.R (S n) (L n)≤_
    push_cast
    linarith
  have ht' : ∀ᶠ n:ℕ in atTop,(n:ℝ)*exp (-S n)≤t n := by
    filter_upwards [ht,eventually_gt_atTop (0:ℕ)] with n ht' hn
    rw [ht',show X n-S n=log (n:ℝ)+(-S n) by rfl,Real.exp_add,
      Real.exp_log (by exact_mod_cast hn)]
  have hbad := Phase.highBad_eventual (S:=S) (t:=t) (u:=u) (1/2) (by norm_num) (by norm_num)
    hS (by exact hSL) hu (Phase.two_sided_implies_upper hmert) ht' (by exact hsmall)
  have hparams := sharp_numeric_eventual hR0 hS hsmall hyS hy ht
  have hgraphparams := sharp_graph_numeric_eventual_triple (M:=M) (l:=l) hδ hld hR0 hS hyS hy
  let d := sharpD δ S
  let D := fun n=>3*d n
  have hDlog : ∀ᶠ n in atTop, log (D n:ℝ)≤(2*δ)*S n :=
    hgraphparams.mono (fun _ h=>h.2.2.1)
  have hyM : ∀ᶠ n in atTop,M≤y n := by
    filter_upwards [hY.eventually_ge_atTop (log (M:ℝ))] with n hn
    dsimp [y,sampleY]
    exact Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp hn)
  have hypos : ∀ᶠ n in atTop,0<y n := hy.mono fun n hn=>by change 2≤y n at hn; omega
  have hLS : Tendsto (fun n=>L n/S n) atTop (𝓝 0) := by
    apply hSL.inv_tendsto_atTop.congr
    intro n
    change (S n/L n)⁻¹=L n/S n
    rw [inv_div]
  have hAM := sharp_single_margin_eventual (D:=D) (δ:=2*δ) hC (by positivity) hδC hS hsmall hLS hKratio hyS hDlog
    (hy.mono fun n hn=>by change 2≤y n at hn; exact Real.log_nonneg (by exact_mod_cast (show 1≤y n by omega)))
  have hmed := sharp_medium_margin_eventual R0 hR0 y hS hLS hyS hypos
  have hSX : ∀ᶠ n in atTop, 0≤X n-3*S n := by
    filter_upwards [hsmall.eventually_le_const (show 0<(1/3:ℝ) by norm_num),X_tendsto.eventually_gt_atTop 0] with n hs hx
    have := (div_le_iff₀ hx).mp hs
    linarith
  obtain ⟨Dm,hDm,hM⟩ := hmert
  have hMert : ∀ᶠ n in atTop, ∑ p∈n.primesLE,(1:ℝ)/(Nat.cast p : ℝ) ≤ L n+Dm := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    simpa [Param.primeHarmonic,L,X] using (hM n hn).2
  filter_upwards [hy,hcap,hbad,hparams,hKtop.eventually_ge_atTop 1,
    L_tendsto.eventually_ge_atTop (max 1 Dm),hMert,hAM,hmed,hgraphparams,hyM,hSX] with n hy' hcap' hbad' hpar hK hLn hm' hAM' hmed' hgp hyM' hSX'
  change 2≤y n at hy'
  change 4*u n≤y n/2 ∧ (y n:ℝ)≥32*S n at hcap'
  change 1≤K n at hK
  have hL1 : 1≤L n := (le_max_left _ _).trans hLn
  have hLD : Dm≤L n := (le_max_right _ _).trans hLn
  have hKy : K n≤y n := by
    dsimp [K,sampleK]
    exact (div_le_self (by positivity) (by linarith))
  have hweights : ∑ p∈roughPool n (y n),K n/(Nat.cast p : ℝ)≤(((y n/2:ℕ):ℝ))/4 := by
    calc
      _ = K n*∑ p∈roughPool n (y n),(1:ℝ)/(Nat.cast p : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ K n*∑ p∈n.primesLE,(1:ℝ)/(Nat.cast p : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => by positivity)
      _ ≤ K n*(L n+Dm) := mul_le_mul_of_nonneg_left hm' (by linarith)
      _ ≤ K n*(2*L n) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = (y n:ℝ)/50 := by dsimp [K,sampleK]; field_simp; ring
      _ ≤ _ := by
        have J : y n≤2*(y n/2)+1 := by omega
        have J' : (y n:ℝ)≤2*((y n/2:ℕ):ℝ)+1 := by exact_mod_cast J
        have H' : (1:ℝ)≤((y n/2:ℕ):ℝ) := by exact_mod_cast (show 1≤y n/2 by omega)
        linarith
  obtain ⟨hB,hBn,hT,hTB,hm,hlabel,hhigh,hbands,hsmooth,hrn,hone,hmLog,hrLog⟩ := hpar
  obtain ⟨hdlarge,hpaths,hdlog,hTlog⟩ := hgp
  have hdpos : 0<d n := by
    change 2*d n+R0*y n+M≤3*d n at hdlarge
    dsimp [M] at hdlarge
    omega
  have hrpos : 0<R0*y n := Nat.mul_pos hR0 (by omega)
  have hrbig : 8*M*y n≤R0*y n := by rfl
  have hrbig' : 16*y n≤R0*y n := by
    apply Nat.mul_le_mul_right
    dsimp [R0,M]
    omega
  have hbudget : R0*y n/2+1+2*u n≤R0*y n := by omega
  have hcover : y n+y n/2+(R0*y n/2+1)≤R0*y n := by omega
  have hDlarge : 2*d n+R0*y n+(4*l+2)≤D n := hdlarge
  have hn : 0<n := by omega
  have hmLog' : log (n:ℝ)-S n-(5*L n+log 2)≤log (sharpM S n:ℝ) := by
    change X n-S n-(5*L n+log 2)≤_
    linarith only [hmLog]
  have h2y : 2*y n≤R0*y n := by omega
  change f (n.primeCounting+t n) n≤R0*y n
  apply f_le
  apply sharp_finite_gate (t:=t n) (u:=u n) (B:=upperB n) (T:=sharpT S n) (m:=sharpM S n)
    (D:=D n) (d:=d n) (l:=l)
    hy' hB hBn hT hTB hm (hbad'.trans (by omega)) le_rfl hhigh hbands hlabel hcap'.1
    hbudget hcover hsmooth hrn hK hKy hweights hone ?_ hpaths hDlarge h2y ?_
    (hgraph (d n) l (y n) (R0*y n) hlpos hrbig hyM')
  · intro P hP hPB hPT _
    exact medium_pair_gate hn hP hm hrpos (hPB.trans hBn) hK (hTlog P hPT) hmLog' hmed'
  · intro P Q hP hQ hQP hPT _
    have hPL : log (P:ℝ)≤3*S n := by
      have H : (P:ℝ)≤exp (3*S n) :=
        (show (P:ℝ)≤(sharpT S n:ℝ) by exact_mod_cast hPT).trans (Nat.floor_le (by positivity))
      exact Real.log_le_iff_le_exp (by exact_mod_cast hP) |>.mpr H
    exact single_gate hn hP hQ hm (by dsimp [D]; omega) hQP hK hSX' hPL hmLog' hAM'

#print axioms growth_sharp_upper_eventual_of_graph
end Erdos983Intermediate.Growth
