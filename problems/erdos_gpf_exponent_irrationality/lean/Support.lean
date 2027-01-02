module

public import problems.erdos_gpf_exponent_irrationality.lean.FiniteAP
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Sigma

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset Filter Topology

/-- One candidate support point per admissible u and largest prime p. -/
def supportFiber (M r X p : ℕ) : Finset ℕ :=
  (Ico 2 (X/p+1)).filter (fun u => p*u%M=r ∧ u.maxPrimeFac≤p ∧ (u-1).maxPrimeFac≤p)

def primeTail (p Y : ℕ) : Finset ℕ := (primesUpTo Y).filter (fun q => p<q)

theorem supportFiber_spec {M r X p u : ℕ} (hp : p.Prime) (hu : u∈supportFiber M r X p) :
    p*u ∈ (range (X+1)).filter (fun k => k%M=r ∧ 0<coeff k) ∧ (p*u).maxPrimeFac=p := by
  simp only [supportFiber,mem_filter,mem_Ico] at hu
  have hu0 : 0<u := by omega
  have hpu1 : (p*(u-1)).maxPrimeFac=p := by
    rw [Nat.maxPrimeFac_mul hp.ne_zero (by omega),hp.maxPrimeFac_eq_self,max_eq_left hu.2.2.2]
  have he : shifted (p*(u-1))=p*u := by
    rw [shifted,hpu1,← Nat.mul_succ]
    congr 1; omega
  have hc : 0<coeff (p*u) := by
    unfold coeff
    apply card_pos.mpr
    refine ⟨p*(u-1),?_⟩
    simp only [mem_filter,mem_Ico]
    exact ⟨⟨Nat.mul_pos hp.pos (by omega), (shifted_ge _).trans_eq he |>.trans_lt (by omega)⟩,he⟩
  constructor
  · simp only [mem_filter,mem_range]
    have h := (Nat.mul_le_mul_left p (show u≤X/p by omega)).trans (Nat.mul_div_le X p)
    exact ⟨by omega,hu.2.1,hc⟩
  · rw [Nat.maxPrimeFac_mul hp.ne_zero hu0.ne',hp.maxPrimeFac_eq_self,max_eq_left hu.2.2.1]

theorem support_fiber_count_le {M r X : ℕ} (S : Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    ∑ p∈S,(supportFiber M r X p).card ≤ supportAP M r X := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun a : Sigma (fun _ : ℕ=>ℕ) => a.1*a.2)
  · intro a ha
    simp only [Finset.mem_coe,mem_sigma] at ha
    exact (supportFiber_spec (hS a.1 ha.1) ha.2).1
  · intro a ha b hb he
    simp only [Finset.mem_coe,mem_sigma] at ha hb
    have h1 := (supportFiber_spec (hS a.1 ha.1) ha.2).2
    have h2 := (supportFiber_spec (hS b.1 hb.1) hb.2).2
    change a.1*a.2=b.1*b.2 at he
    have hab : a.1=b.1 := by rw [← h1,he,h2]
    have hab' : a.2=b.2 := by
      apply Nat.eq_of_mul_eq_mul_left (hS a.1 ha.1).pos
      simpa only [hab] using he
    cases a; cases b; cases hab; cases hab'; rfl

private theorem prime_coprime_of_gt {M p : ℕ} (hp : p.Prime) (hM : 0<M) (hMp : M<p) : M.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hMp) (Nat.le_of_dvd hM h))).symm

/-- If p is above sqrt X, every u≤X/p is p-smooth and so is u−1. -/
theorem supportFiber_big_lower {M r X p : ℕ} (hM : 0<M) (hr : r<M)
    (hp : p.Prime) (hMp : M<p) (hbig : X<p^2) :
    (X:ℝ)/((M:ℝ)*(p:ℝ))-3 ≤ (supportFiber M r X p).card := by
  classical
  let Y := X/p
  obtain ⟨b,hb,hres⟩ := affine_residue hM (prime_coprime_of_gt hp hM hMp) hr 0
  let A := apSet M b Y
  have hAsub : A ⊆ insert 1 (supportFiber M r X p) := by
    intro u hu
    obtain ⟨hu1,huY,huR⟩ := mem_apSet.mp hu
    apply mem_insert.mpr
    by_cases h : u=1
    · exact Or.inl h
    · right
      have hup : u<p := by
        by_contra! hbad
        have huX : p*u≤X := (Nat.mul_le_mul_left _ huY).trans (Nat.mul_div_le X p)
        nlinarith [Nat.mul_le_mul_left p hbad]
      simp only [supportFiber,mem_filter,mem_Ico]
      exact ⟨⟨by omega,by omega⟩,by simpa using (hres u).mpr huR,Nat.maxPrimeFac_le.trans hup.le,Nat.maxPrimeFac_le.trans (by omega)⟩
  have hAc := (card_le_card hAsub).trans (card_insert_le _ _)
  have hAc' : (A.card:ℝ)≤(supportFiber M r X p).card+1 := by exact_mod_cast hAc
  have hAP := (abs_le.mp (ap_count_real hM hb Y)).1
  have hdiv := (nat_div_real_bounds hp.pos X).2
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hM0 : (0:ℝ)<M := by positivity
  have hdiv' : (X:ℝ)/((M:ℝ)*(p:ℝ)) ≤ (Y:ℝ)/M+1 := by
    rw [mul_comm (M:ℝ),← div_div]
    apply (div_le_iff₀ hM0).2
    rw [add_mul,div_mul_cancel₀ _ hM0.ne',one_mul]
    linarith
  change -(1:ℝ)≤(A.card:ℝ)-(Y:ℝ)/M at hAP
  linarith

/-- Count a fixed residue of u where q divides u−1, excluding u=1. -/
private theorem predecessor_multiples_upper {M b Y q : ℕ} (hM:0<M) (hb:b<M)
    (hq:0<q) (hc:M.Coprime q) :
    (((apSet M b Y).filter (fun u => 2≤u ∧ q∣u-1)).card:ℝ) ≤ (Y:ℝ)/((M:ℝ)*(q:ℝ))+1 := by
  classical
  obtain ⟨b',hb',hres⟩ := affine_residue hM (Nat.coprime_one_right M) hb 1
  have hcard : ((apSet M b Y).filter (fun u => 2≤u ∧ q∣u-1)).card ≤ ((apSet M b' Y).filter (fun v => q∣v)).card := by
    apply card_le_card_of_injOn (fun u : ℕ => u-1)
    · intro u hu
      simp only [Finset.mem_coe,mem_filter,mem_apSet] at hu ⊢
      have he : u-1+1=u := by omega
      have hh := (hres (u-1)).mp (by simpa [he] using hu.1.2.2)
      exact ⟨⟨by omega,by omega,hh⟩,hu.2.2⟩
    · intro u hu v hv he
      simp only [Finset.mem_coe,mem_filter,mem_apSet] at hu hv
      change u-1=v-1 at he
      omega
  have hcard' : (((apSet M b Y).filter (fun u => 2≤u ∧ q∣u-1)).card:ℝ) ≤ (((apSet M b' Y).filter (fun v => q∣v)).card:ℝ) := by exact_mod_cast hcard
  have h := (abs_le.mp (multiples_ap_real hM hq hc hb' Y)).2
  rw [mul_comm (q:ℝ)] at h
  linarith

/-- Per-prime support bound using only the two elementary union bounds. -/
theorem supportFiber_medium_lower {M r X p : ℕ} (hM:0<M) (hr:r<M)
    (hp:p.Prime) (hMp:M<p) :
    (X/p:ℕ)/(M:ℝ) * (1-2*(∑ q∈primeTail p (X/p), (q:ℝ)⁻¹)) -2 -2*(primeCount (X/p):ℝ)
      ≤ (supportFiber M r X p).card := by
  classical
  let Y := X/p
  obtain ⟨b,hb,hres⟩ := affine_residue hM (prime_coprime_of_gt hp hM hMp) hr 0
  let A := apSet M b Y
  let Q := primeTail p Y
  let B (q : ℕ) := (A.filter (fun u => q∣u)) ∪ (A.filter (fun u => 2≤u ∧ q∣u-1))
  have hAsub : A ⊆ insert 1 (supportFiber M r X p) ∪ Q.biUnion B := by
    intro u hu
    obtain ⟨hu1,huY,huR⟩ := mem_apSet.mp hu
    simp only [mem_union,mem_insert,mem_biUnion]
    by_cases h1 : u=1
    · exact Or.inl (Or.inl h1)
    have h2 : 2≤u := by omega
    by_cases hgood : u.maxPrimeFac≤p ∧ (u-1).maxPrimeFac≤p
    · exact Or.inl (Or.inr (by simp only [supportFiber,mem_filter,mem_Ico]; exact ⟨⟨h2,by omega⟩,by simpa using (hres u).mpr huR,hgood.1,hgood.2⟩))
    right
    push Not at hgood
    by_cases hU : p<u.maxPrimeFac
    · let q := u.maxPrimeFac
      have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
      refine ⟨q,?_,?_⟩
      · simp only [Q,primeTail,mem_filter,mem_primesUpTo]
        exact ⟨⟨Nat.maxPrimeFac_le.trans huY,hq⟩,hU⟩
      · simp only [B,mem_union,mem_filter]
        exact Or.inl ⟨hu,Nat.maxPrimeFac_dvd⟩
    · let q := (u-1).maxPrimeFac
      have hqL : p<q := hgood (not_lt.mp hU)
      have hqN : 1<u-1 := Nat.one_lt_maxPrimeFac_iff.mp (hp.one_lt.trans hqL)
      have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hqN
      refine ⟨q,?_,?_⟩
      · simp only [Q,primeTail,mem_filter,mem_primesUpTo]
        exact ⟨⟨Nat.maxPrimeFac_le.trans (by omega),hq⟩,hqL⟩
      · simp only [B,mem_union,mem_filter]
        exact Or.inr ⟨hu,h2,Nat.maxPrimeFac_dvd⟩
  have hAc := (card_le_card hAsub).trans (card_union_le _ _)
  have hAc' : (A.card:ℝ) ≤ (supportFiber M r X p).card+1+∑ q∈Q,(B q).card := by
    have hh := (Nat.add_le_add (card_insert_le 1 (supportFiber M r X p)) (card_biUnion_le : (Q.biUnion B).card ≤ ∑ q∈Q,(B q).card))
    exact_mod_cast hAc.trans hh
  have hB (q:ℕ) (hq:q∈Q) : ((B q).card:ℝ)≤2*((Y:ℝ)/M*(q:ℝ)⁻¹)+2 := by
    have hq0 : q∈primesUpTo Y ∧ p<q := mem_filter.mp hq
    obtain ⟨hqY,hqP⟩ := mem_primesUpTo.mp hq0.1
    have hqp := hq0.2
    have hc := prime_coprime_of_gt hqP hM (hMp.trans hqp)
    have h1 := (abs_le.mp (multiples_ap_real hM hqP.pos hc hb Y)).2
    have h2 := predecessor_multiples_upper hM hb hqP.pos hc (Y:=Y)
    have h3 : ((B q).card:ℝ) ≤ ((A.filter (fun u=>q∣u)).card:ℝ)+((A.filter (fun u=>2≤u ∧ q∣u-1)).card:ℝ) := by exact_mod_cast card_union_le _ _
    have he : (Y:ℝ)/((q:ℝ)*(M:ℝ))=(Y:ℝ)/M*(q:ℝ)⁻¹ := by ring
    have he' : (Y:ℝ)/((M:ℝ)*(q:ℝ))=(Y:ℝ)/M*(q:ℝ)⁻¹ := by ring
    rw [he] at h1; rw [he'] at h2
    change ((A.filter (fun u=>q∣u)).card:ℝ)-(Y:ℝ)/M*(q:ℝ)⁻¹ ≤ 1 at h1
    change ((A.filter (fun u=>2≤u ∧ q∣u-1)).card:ℝ) ≤ (Y:ℝ)/M*(q:ℝ)⁻¹+1 at h2
    linarith
  have hSum : (∑ q∈Q,((B q).card:ℝ)) ≤ 2*((Y:ℝ)/M)*(∑ q∈Q,(q:ℝ)⁻¹)+2*Q.card := by
    calc
      _ ≤ ∑ q∈Q, (2*((Y:ℝ)/M*(q:ℝ)⁻¹)+2) := sum_le_sum hB
      _ = _ := by simp [sum_add_distrib, mul_assoc, ← mul_sum]; ring
  have hQc : (Q.card:ℝ)≤(primeCount Y:ℝ) := by
    exact_mod_cast card_filter_le (primesUpTo Y) (fun q=>p<q)
  have hAP := (abs_le.mp (ap_count_real hM hb Y)).1
  change -(1:ℝ)≤(A.card:ℝ)-(Y:ℝ)/M at hAP
  change (Y:ℝ)/M*(1-2*(∑ q∈Q,(q:ℝ)⁻¹))-2-2*(primeCount Y:ℝ) ≤ _
  push_cast at hAc'
  linarith

private theorem log_five_four_lt : Real.log (5/4) < (23/100:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=(-1/4:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  have h' := (abs_le.mp h).2
  linarith

private theorem log_nine_eight_gt : (116/1000:ℝ) < Real.log (9/8) := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=(-1/8:ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  have h' := (abs_le.mp h).1
  linarith

private theorem primeCount_small (hP : PrimeEstimates) {M : ℕ} (hM : 0<M) :
    ∀ᶠ Y : ℕ in atTop, (primeCount Y:ℝ) ≤ (Y:ℝ)/(1500*(M:ℝ)) := by
  obtain ⟨C,hC,hcheb⟩ := hP.cheb
  have hE := tendsto_log_nat.eventually_ge_atTop (1500*(M:ℝ)*C)
  filter_upwards [hE,eventually_ge_atTop (2:ℕ)] with Y hY hY2
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hY0 : 0<Real.log Y := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  refine (hcheb Y hY2).trans ?_
  apply (div_le_div_iff₀ hY0 (by positivity)).2
  have hYnonneg : 0≤(Y:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_right hY hYnonneg
  nlinarith

private theorem high_prime_sq {X p : ℕ} (hX : 1≤X) (hp : p∈primeBand X (1/2) 1) : X<p^2 := by
  have h0 := (mem_primeBand.mp hp).1
  have hL : (X:ℝ)^(1/2:ℝ) < (p:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show powFloor X (1/2)+1≤p by omega))
  have hX0 : 0≤(X:ℝ) := by positivity
  have hE : ((X:ℝ)^(1/2:ℝ))^2 = (X:ℝ) := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hx : 0≤(X:ℝ)^(1/2:ℝ) := Real.rpow_nonneg hX0 _
  exact_mod_cast (show (X:ℝ)<(p:ℝ)^2 by nlinarith)

private theorem medium_quot_ge {X p : ℕ} (hp : p∈primeBand X (4/9) (1/2)) :
    powFloor X (1/2) ≤ X/p := by
  have h := mem_primeBand.mp hp
  apply (Nat.le_div_iff_mul_le h.2.2.pos).2
  have hX0 : 0≤(X:ℝ) := by positivity
  have hf : (powFloor X (1/2):ℝ)≤(X:ℝ)^(1/2:ℝ) := Nat.floor_le (Real.rpow_nonneg hX0 _)
  have hpu : (p:ℝ)≤(X:ℝ)^(1/2:ℝ) := (by exact_mod_cast h.2.1 : (p:ℝ)≤(powFloor X (1/2):ℝ)).trans hf
  have hE : (X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/2:ℝ)=X := by
    rw [← pow_two,← Real.rpow_mul_natCast hX0]; norm_num
  exact_mod_cast (show (powFloor X (1/2):ℝ)*(p:ℝ)≤X by
    rw [← hE]
    exact mul_le_mul hf hpu (by positivity) (Real.rpow_nonneg hX0 _))

private theorem medium_tail_subset {X p : ℕ} (hX : 1≤X)
    (hp : p∈primeBand X (4/9) (1/2)) : primeTail p (X/p) ⊆ primeBand X (4/9) (5/9) := by
  have hp0 := mem_primeBand.mp hp
  have hpP : 0<(p:ℝ) := by exact_mod_cast hp0.2.2.pos
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hL : (X:ℝ)^(4/9:ℝ)<(p:ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (show powFloor X (4/9)+1≤p by have := hp0.1; omega))
  have hY : ((X/p:ℕ):ℝ)≤(X:ℝ)^(5/9:ℝ) := by
    refine (Nat.cast_div_le : ((X/p:ℕ):ℝ)≤(X:ℝ)/(p:ℝ)).trans ?_
    apply (div_le_iff₀ hpP).2
    have he : (X:ℝ)^(5/9:ℝ)*(X:ℝ)^(4/9:ℝ)=X := by rw [← Real.rpow_add hX0]; norm_num
    calc
      (X:ℝ) = (X:ℝ)^(5/9:ℝ)*(X:ℝ)^(4/9:ℝ) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hL.le (Real.rpow_nonneg hX0.le _)
  have hY' : X/p≤powFloor X (5/9) := (Nat.le_floor_iff (Real.rpow_nonneg hX0.le _)).mpr hY
  intro q hq
  simp only [primeTail,mem_filter,mem_primesUpTo] at hq
  exact mem_primeBand.mpr ⟨hp0.1.trans hq.2,hq.1.1.trans hY',hq.1.2⟩

private theorem high_medium_disjoint (X : ℕ) : Disjoint (primeBand X (1/2) 1) (primeBand X (4/9) (1/2)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have h1 := (mem_primeBand.mp hp).1
  have h2 := (mem_primeBand.mp hq).2.1
  omega

private theorem high_medium_subset {X : ℕ} (hX : 1≤X) :
    primeBand X (1/2) 1 ∪ primeBand X (4/9) (1/2) ⊆ primesUpTo X := by
  intro p hp
  simp only [mem_union,mem_primeBand] at hp
  have hf : powFloor X 1 = X := by simp [powFloor]
  have hX1 : (1:ℝ)≤X := by exact_mod_cast hX
  have hfu : powFloor X (1/2)≤X := by
    have hc : (powFloor X (1/2):ℝ)≤(X:ℝ) :=
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)).trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 (show (1/2:ℝ)≤1 by norm_num))
    exact_mod_cast hc
  rcases hp with h|h
  · exact mem_primesUpTo.mpr ⟨h.2.1.trans_eq hf,h.2.2⟩
  · exact mem_primesUpTo.mpr ⟨h.2.1.trans hfu,h.2.2⟩

private theorem support_medium_uniform (hP : PrimeEstimates) {M r : ℕ} (hM : 0<M) (hr:r<M) :
    ∀ᶠ X : ℕ in atTop, ∀ p∈primeBand X (4/9) (1/2),
      (53/100:ℝ)*((X:ℝ)/((M:ℝ)*(p:ℝ)))-3 ≤ (supportFiber M r X p).card := by
  obtain ⟨Y0,hY0⟩ := eventually_atTop.1 (primeCount_small hP hM)
  have hYev := (tendsto_powFloor (a:=(1/2:ℝ)) (by norm_num)).eventually_ge_atTop Y0
  have hMev := (tendsto_powFloor (a:=(4/9:ℝ)) (by norm_num)).eventually_ge_atTop M
  have htail0 := prime_band_tendsto hP (a:=(4/9:ℝ)) (b:=5/9) (by norm_num) (by norm_num)
  have htail : Tendsto (fun X : ℕ => ∑ q∈primeBand X (4/9) (5/9), (q:ℝ)⁻¹) atTop (𝓝 (Real.log (5/4))) := by
    convert htail0 using 2; norm_num
  have hte := htail.eventually_lt_const log_five_four_lt
  filter_upwards [eventually_ge_atTop (1:ℕ),hYev,hMev,hte] with X hX hY hMX hT
  intro p hp
  have hp0 := mem_primeBand.mp hp
  have hpM : M<p := hMX.trans_lt hp0.1
  let Y := X/p
  have hP0 : (0:ℝ)<p := by exact_mod_cast hp0.2.2.pos
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have hY1 : Y0≤Y := hY.trans (medium_quot_ge hp)
  have hC := hY0 Y hY1
  have hC' : (primeCount Y:ℝ) ≤ ((Y:ℝ)/M)/1500 := by convert hC using 1; ring
  have htailLe : ∑ q∈primeTail p Y,(q:ℝ)⁻¹ ≤ ∑ q∈primeBand X (4/9) (5/9), (q:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (medium_tail_subset hX hp) (by intro q _ _; positivity)
  have hS := supportFiber_medium_lower (X:=X) hM hr hp0.2.2 hpM
  have hfact : (54/100:ℝ) ≤ 1-2*(∑ q∈primeTail p Y,(q:ℝ)⁻¹) := by linarith
  have hmult := mul_le_mul_of_nonneg_left hfact (show 0≤(Y:ℝ)/M by positivity)
  have hS' : (53/100:ℝ)*((Y:ℝ)/M)-2 ≤ (supportFiber M r X p).card := by
    change (Y:ℝ)/M*(1-2*(∑ q∈primeTail p Y,(q:ℝ)⁻¹))-2-2*(primeCount Y:ℝ) ≤ _ at hS
    linarith [show 0≤(Y:ℝ)/M by positivity]
  have hdiv := (nat_div_real_bounds hp0.2.2.pos X).2
  have hdiv' : (X:ℝ)/((M:ℝ)*(p:ℝ)) ≤ (Y:ℝ)/M+1 := by
    rw [mul_comm (M:ℝ),← div_div]
    apply (div_le_iff₀ hM0).2
    rw [add_mul,div_mul_cancel₀ _ hM0.ne',one_mul]
    linarith
  linarith

/-- The nonzero fibers occupy uniformly more than 3/4 of every fixed residue
class. The explicit rational 751/1000 leaves a strict margin. -/
theorem support_density (hP : PrimeEstimates) (M r : ℕ) (hM : 0<M) (hr:r<M) :
    ∀ᶠ X : ℕ in atTop, (751/1000:ℝ)/(M:ℝ) ≤ (supportAP M r X:ℝ)/X := by
  have hhigh0 := prime_band_tendsto hP (a:=(1/2:ℝ)) (b:=1) (by norm_num) (by norm_num)
  have hhigh : Tendsto (fun X : ℕ => ∑ p∈primeBand X (1/2) 1, (p:ℝ)⁻¹) atTop (𝓝 (Real.log 2)) := by convert hhigh0 using 2; norm_num
  have hbig := hhigh.eventually_const_le (show (692/1000:ℝ)<Real.log 2 by linarith [Real.log_two_gt_d9])
  have hmedium0 := prime_band_tendsto hP (a:=(4/9:ℝ)) (b:=1/2) (by norm_num) (by norm_num)
  have hmedium : Tendsto (fun X : ℕ => ∑ p∈primeBand X (4/9) (1/2), (p:ℝ)⁻¹) atTop (𝓝 (Real.log (9/8))) := by convert hmedium0 using 2; norm_num
  have hmed := hmedium.eventually_const_le log_nine_eight_gt
  have hMev := (tendsto_powFloor (a:=(1/2:ℝ)) (by norm_num)).eventually_ge_atTop M
  filter_upwards [eventually_ge_atTop (1:ℕ),hbig,hmed,hMev,primeCount_small hP hM,support_medium_uniform hP hM hr] with X hX hbig' hmed' hMbig hC hmedFiber
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  let U := primeBand X (1/2) 1
  let V := primeBand X (4/9) (1/2)
  have hUV := high_medium_disjoint X
  have hCard := support_fiber_count_le (M:=M) (r:=r) (X:=X) (U∪V) (by intro p hp; rcases mem_union.mp hp with h|h; exact (mem_primeBand.mp h).2.2; exact (mem_primeBand.mp h).2.2)
  rw [sum_union hUV] at hCard
  have hCard' : (∑ p∈U,((supportFiber M r X p).card:ℝ))+(∑ p∈V,((supportFiber M r X p).card:ℝ)) ≤ (supportAP M r X:ℝ) := by exact_mod_cast hCard
  have hb (p:ℕ) (hp:p∈U) : (X:ℝ)/((M:ℝ)*(p:ℝ))-3 ≤ (supportFiber M r X p).card :=
    supportFiber_big_lower hM hr (mem_primeBand.mp hp).2.2 (hMbig.trans_lt (mem_primeBand.mp hp).1) (high_prime_sq hX hp)
  have hSb := sum_le_sum hb
  have hSm := sum_le_sum hmedFiber
  have hSb' : ((X:ℝ)/M)*(∑ p∈U,(p:ℝ)⁻¹)-3*U.card ≤ ∑ p∈U,((supportFiber M r X p).card:ℝ) := by
    convert hSb using 1
    rw [sum_sub_distrib,mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    congr 1
    · apply sum_congr rfl; intro p hp; ring
    · ring
  have hSm' : (53/100:ℝ)*((X:ℝ)/M)*(∑ p∈V,(p:ℝ)⁻¹)-3*V.card ≤ ∑ p∈V,((supportFiber M r X p).card:ℝ) := by
    convert hSm using 1
    rw [sum_sub_distrib,mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    congr 1
    · apply sum_congr rfl; intro p hp; ring
    · ring
  have hUVc : (U.card:ℝ)+V.card ≤ primeCount X := by
    have hh := card_le_card (high_medium_subset hX)
    rw [card_union_of_disjoint hUV] at hh
    exact_mod_cast hh
  have hC' : (primeCount X:ℝ)≤((X:ℝ)/M)/1500 := by convert hC using 1; ring
  have hB := mul_le_mul_of_nonneg_left hbig' (show 0≤(X:ℝ)/M by positivity)
  have hV := mul_le_mul_of_nonneg_left hmed' (show 0≤(53/100:ℝ)*((X:ℝ)/M) by positivity)
  apply (le_div_iff₀ hX0).2
  have he : (751/1000:ℝ)/(M:ℝ)*(X:ℝ)=(751/1000:ℝ)*((X:ℝ)/M) := by ring
  rw [he]
  linarith

theorem support_AP (hP : PrimeEstimates) {M r : ℕ} (hM : 0<M) (hr:r<M) :
    ∀ᶠ X : ℕ in atTop, (3/4:ℝ)*(X:ℝ)/M < (supportAP M r X:ℝ) := by
  filter_upwards [support_density hP M r hM hr,eventually_ge_atTop (1:ℕ)] with X h hX
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hM0 : 0<(M:ℝ) := by exact_mod_cast hM
  have h1 := (le_div_iff₀ hX0).mp h
  calc
    (3/4:ℝ)*(X:ℝ)/M < (751/1000:ℝ)/M*(X:ℝ) := by
      have hh := mul_lt_mul_of_pos_right (show (3/4:ℝ)<751/1000 by norm_num) (show 0<(X:ℝ)/M by positivity)
      convert hh using 1 <;> ring
    _ ≤ _ := h1

end ErdosGPF
