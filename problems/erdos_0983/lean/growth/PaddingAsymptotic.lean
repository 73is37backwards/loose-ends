module
public import problems.erdos_0983.lean.growth.PaddingFinite
public import problems.erdos_0983.lean.growth.PolyNumeric
public import problems.erdos_0983.lean.growth.PolyPartition
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

theorem half_prime_count_eventual : ∀ᶠ n:ℕ in atTop,3*(n/2).primeCounting≤2*n.primeCounting := by
  have hn2 : Tendsto (fun n:ℕ=>n/2) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro N
    filter_upwards [eventually_ge_atTop (2*N)] with n hn
    omega
  filter_upwards [Param.pnt_tenth_bounds,hn2.eventually Param.pnt_tenth_bounds,
    X_tendsto.eventually_ge_atTop (20*log 3),eventually_ge_atTop (4:ℕ)] with n hpn hph hx hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hhalf : 0<((n/2:ℕ):ℝ) := by exact_mod_cast (show 0<n/2 by omega)
  have hL : (19/20:ℝ)*X n≤log ((n/2:ℕ):ℝ) := by
    have H : (n:ℝ)/3≤((n/2:ℕ):ℝ) := by
      have J : n≤3*(n/2) := by omega
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by exact_mod_cast (show n≤(n/2)*3 by omega))
    have J := Real.log_le_log (by positivity : 0<(n:ℝ)/3) H
    rw [Real.log_div hnR.ne' (by norm_num)] at J
    change (19/20:ℝ)*log (n:ℝ)≤_
    change 20*log 3≤log (n:ℝ) at hx
    linarith
  have hhalf' : ((n/2:ℕ):ℝ)≤(n:ℝ)/2 := Nat.cast_div_le
  have Hhalf := mul_le_mul_of_nonneg_left hL (show 0≤((n/2).primeCounting:ℝ) by positivity)
  have H1 : ((n/2).primeCounting:ℝ)*((19/20:ℝ)*X n)≤(11/10:ℝ)*(n:ℝ)/2 :=
    Hhalf.trans (hph.2.trans (by linarith only [hhalf']))
  have H2 : (9/10:ℝ)*n≤(n.primeCounting:ℝ)*X n := hpn.1
  have hx0 : 0<X n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have J : (3:ℝ)*((n/2).primeCounting:ℝ)*X n≤2*(n.primeCounting:ℝ)*X n := by
    nlinarith only [H1,H2,hnR]
  exact_mod_cast (le_of_mul_le_mul_right J hx0)

noncomputable def paddingCut (r:ℕ) : ℕ := sampleY ((3/4:ℝ)*log (r:ℝ))

theorem paddingCut_scale {r:ℕ→ℕ} {a:ℝ} (ha:0<a)
    (hr:Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 a)) :
    (∀ᶠ n in atTop,2≤paddingCut (r n)) ∧
    Tendsto (fun n=>log (paddingCut (r n):ℝ)/X n) atTop (𝓝 ((3/4:ℝ)*a)) := by
  apply poly_floor_scale (by positivity : 0<(3/4:ℝ)*a)
  simpa only [mul_div_assoc] using hr.const_mul (3/4:ℝ)

/-- Every polynomial-sized radius strictly between n^0 and n^1 can be reached
from a smaller witness. The proof uses fixed-radius fallbacks, not monotonicity
of f in witness size. -/
theorem padding_numeric_eventual (hmert:Param.PublishedTwoSidedMertens)
    {r:ℕ→ℕ} {a:ℝ} (ha:0<a) (ha1:a<1)
    (hr:Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 a))
    (hr0:∀ᶠ n in atTop,0<r n) :
    ∀ᶠ n in atTop,
    let J:=paddingCut (r n)
    1≤J ∧ J≤r n ∧ r n≤n.primeCounting ∧
    (∀ a∈Icc 1 n,(a.primeFactors.card:ℝ)≤(r n:ℝ)/2) ∧
    (∑ p∈n.primesLE,paddingWeight J p≤(r n:ℝ)/4) ∧
    (r n:ℝ)<(1/8:ℝ)*(n.primeCounting:ℝ)*(J:ℝ)^2/n ∧
    4*r n<3*n.primeCounting ∧ 4*((n/2).primeCounting+r n+1)*r n<3*(r n-J)*n.primeCounting := by
  let J := fun n=>paddingCut (r n)
  obtain ⟨hJ,hJL⟩ := paddingCut_scale ha hr
  change (∀ᶠ n in atTop,2≤J n) at hJ
  change Tendsto (fun n=>log (J n:ℝ)/X n) atTop (𝓝 ((3/4:ℝ)*a)) at hJL
  have hJR : ∀ᶠ n in atTop,0<(J n:ℝ) := hJ.mono (fun n h=>by exact_mod_cast (show 0<J n by omega))
  have hrR : ∀ᶠ n in atTop,0<(r n:ℝ) := hr0.mono (fun n h=>by exact_mod_cast h)
  have hπ : ∀ᶠ n:ℕ in atTop,0<(n.primeCounting:ℝ) := by
    filter_upwards [Param.pnt_tenth_bounds,eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hX := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn1)
    by_contra! h
    linarith only [hn.1,hnR,mul_nonpos_of_nonpos_of_nonneg h hX.le]
  have hJr : ∀ᶠ n in atTop,30*J n≤r n := by
    have H := poly_log_mul (f:=fun _=>(30:ℝ)) (g:=fun n=>(J n:ℝ))
      (Eventually.of_forall (fun _=>by norm_num)) hJR (poly_log_const _) hJL
    have T := poly_log_lt (show 0+3/4*a<a by linarith) (hJR.mono (fun _ h=>by positivity)) hrR H hr
    filter_upwards [T] with n hn
    exact_mod_cast hn.le
  have hrπ : ∀ᶠ n in atTop,60*r n≤n.primeCounting := by
    have H := poly_log_mul (f:=fun _=>(60:ℝ)) (g:=fun n=>(r n:ℝ))
      (Eventually.of_forall (fun _=>by norm_num)) hrR (poly_log_const _) hr
    have T := poly_log_lt (show 0+a<1 by linarith) (hrR.mono (fun _ h=>by positivity)) hπ H poly_prime_scale
    filter_upwards [T] with n hn
    exact_mod_cast hn.le
  have hindex : ∀ᶠ n in atTop,(2:ℝ)*((Nat.log 2 n+2:ℕ):ℝ)≤r n := by
    have H := poly_log_mul (f:=fun _=>(2:ℝ)) (g:=fun n=>((Nat.log 2 n+2:ℕ):ℝ))
      (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity))
      (poly_log_const _) poly_log_index
    exact (poly_log_lt (show (0:ℝ)+0<a by linarith) (Eventually.of_forall (fun _=>by positivity)) hrR H hr).mono
      (fun _ h=>h.le)
  have hXlog : Tendsto (fun n=>log (X n)/X n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto X_tendsto).tendsto_div_nhds_zero
  have hX0 := X_tendsto.eventually_gt_atTop 0
  have hwt : ∀ᶠ n in atTop,4*(J n:ℝ)*X n≤r n := by
    have H := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(J n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hJR (poly_log_const _) hJL
    have K := poly_log_mul (f:=fun n=>4*(J n:ℝ)) (g:=X) (hJR.mono (fun _ h=>by positivity)) hX0 H hXlog
    exact (poly_log_lt (show 0+3/4*a+0<a by linarith) (by filter_upwards [hJR,hX0] with n hJ hx; positivity)
      hrR K hr).mono (fun _ h=>h.le)
  have htwo' : ∀ᶠ n in atTop,8*(r n:ℝ)*n<(n.primeCounting:ℝ)*(J n:ℝ)^2 := by
    have hnP : ∀ᶠ n:ℕ in atTop,0<(n:ℝ) := (eventually_gt_atTop (0:ℕ)).mono (fun n h=>by exact_mod_cast h)
    have H := poly_log_mul (f:=fun _=>(8:ℝ)) (g:=fun n=>(r n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hrR (poly_log_const _) hr
    have hnlog : Tendsto (fun n:ℕ=>log (n:ℝ)/X n) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [X_tendsto.eventually_gt_atTop 0] with n hn
      change 1=X n/X n
      rw [div_self hn.ne']
    have K := poly_log_mul (f:=fun n=>8*(r n:ℝ)) (g:=fun n=>(n:ℝ)) (hrR.mono (fun _ h=>by positivity)) hnP H hnlog
    have hJpow := poly_log_pow 2 hJL
    have M := poly_log_mul (f:=fun n=>(n.primeCounting:ℝ)) (g:=fun n=>(J n:ℝ)^2) hπ (hJR.mono (fun _ h=>by positivity)) poly_prime_scale hJpow
    apply poly_log_lt (show 0+a+1<1+(2:ℕ)*(3/4*a) by norm_num; linarith)
      (by filter_upwards [hrR,hnP] with n h hp; positivity)
      (by filter_upwards [hπ,hJR] with n h hp; positivity) K M
  obtain ⟨C,hC,hMert⟩ := hmert
  have hLX : Tendsto (fun n=>L n/X n) atTop (𝓝 0) := hXlog
  have hLsmall : ∀ᶠ n in atTop,L n+C≤X n := by
    filter_upwards [hLX.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),X_tendsto.eventually_ge_atTop (2*C+1)] with n hl hx
    have hx0 : 0<X n := by linarith
    have H := (div_lt_iff₀ hx0).mp hl
    linarith
  filter_upwards [hJ,hJr,hrπ,hindex,hwt,htwo',hLsmall,half_prime_count_eventual,
    hr0,eventually_ge_atTop (2:ℕ)] with n hy hjr hπr hindex' hwt' htwo'' hL hhalf hrn hn
  dsimp only
  have hJ1 : 1≤J n := by omega
  have hjr' : J n≤r n := by omega
  have hrπ' : r n≤n.primeCounting := by omega
  have hcard : ∀ a∈Icc 1 n,(a.primeFactors.card:ℝ)≤(r n:ℝ)/2 := by
    intro a ha
    have H := omega_card_bound ha
    have H' : (a.primeFactors.card:ℝ)≤Nat.log 2 n := by exact_mod_cast H
    push_cast at hindex'
    linarith
  have hweight : ∑ p∈n.primesLE,paddingWeight (J n) p≤(r n:ℝ)/4 := by
    calc
      _≤∑ p∈n.primesLE,(J n:ℝ)/(p:ℝ) := by
        apply sum_le_sum
        intro p hp
        unfold paddingWeight
        split
        · exact (le_div_iff₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)).mpr (by simpa only [one_mul] using (show (p:ℝ)≤J n by exact_mod_cast (show p≤J n by assumption)))
        · rfl
      _=(J n:ℝ)*Param.primeHarmonic n := by
        unfold Param.primeHarmonic
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _≤(J n:ℝ)*(L n+C) := mul_le_mul_of_nonneg_left (hMert n hn).2 (by positivity)
      _≤(J n:ℝ)*X n := mul_le_mul_of_nonneg_left hL (by positivity)
      _≤_ := by linarith
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have htwo : (r n:ℝ)<(1/8:ℝ)*(n.primeCounting:ℝ)*(J n:ℝ)^2/n := by
    apply (lt_div_iff₀ hnR).mpr
    linarith only [htwo'']
  have hone : 4*((n/2).primeCounting+r n+1)*r n<3*(r n-J n)*n.primeCounting := by
    have H : 30*((n/2).primeCounting+r n+1)≤21*n.primeCounting := by omega
    have K : 29*r n≤30*(r n-J n) := by omega
    have H' := Nat.mul_le_mul_right (4*r n) H
    have K' := Nat.mul_le_mul_right (3*n.primeCounting) K
    have hp : 0<r n*n.primeCounting := Nat.mul_pos hrn (by omega)
    nlinarith only [H',K',hp]
  exact ⟨hJ1,hjr',hrπ',hcard,hweight,htwo,by omega,hone⟩

theorem exact_radius_eventual (hmert:Param.PublishedTwoSidedMertens)
    {r:ℕ→ℕ} {a:ℝ} (ha:0<a) (ha1:a<1)
    (hr:Tendsto (fun n=>log (r n:ℝ)/X n) atTop (𝓝 a))
    (hr0:∀ᶠ n in atTop,0<r n) :
    ∀ᶠ n in atTop,∀ A:Finset ℕ,A⊆Icc 1 n→n.primeCounting≤A.card→
      ∀ s≤r n,Witness A s→Witness A (r n) := by
  filter_upwards [padding_numeric_eventual hmert ha ha1 hr hr0,hr0] with n hp hr
  dsimp only at hp
  obtain ⟨hJ,hJr,hrn,hcard,hweight,htwo,hone1,hone2⟩ := hp
  intro A hA hAc s hs hw
  exact exact_radius_gate hA hAc hs hw hJ hJr hr hrn (fun a ha=>hcard a (hA ha)) hweight htwo hone1 hone2

#print axioms half_prime_count_eventual
#print axioms exact_radius_eventual
end Erdos983Intermediate.Growth
