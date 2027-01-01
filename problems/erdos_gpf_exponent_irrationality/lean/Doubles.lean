module

public import problems.erdos_gpf_exponent_irrationality.lean.PrimeEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Sigma

@[expose] public section

namespace ErdosGPF
open Finset Filter Topology

/-- The two inequalities from the joint Dickman law, with its exact moving
threshold n in both coordinates. -/
def lowGPF (a : ℝ) (n : ℕ) : Prop := 2 ≤ n ∧ (n.maxPrimeFac : ℝ) ≤ (n : ℝ)^a

def jointGPF (a b : ℝ) (n : ℕ) : Prop := lowGPF a n ∧ ((n+1).maxPrimeFac : ℝ) ≤ (n : ℝ)^b

def goodGPF (n : ℕ) : Prop := lowGPF (1/3) n ∧ (n : ℝ)^(4/5 : ℝ) < ((n+1).maxPrimeFac : ℝ)

noncomputable def marginalCount (a : ℝ) (X : ℕ) : ℕ := by
  classical
  exact ((range (X+1)).filter (lowGPF a)).card

noncomputable def jointCount (a b : ℝ) (X : ℕ) : ℕ := by
  classical
  exact ((range (X+1)).filter (jointGPF a b)).card

noncomputable def goodCount (X : ℕ) : ℕ := by
  classical
  exact ((range (X+1)).filter goodGPF).card

/-- Published analytic inputs: classical moving-threshold Dickman marginal;
OpenAI, The joint Dickman law for consecutive integers, September 24 2026,
Theorem 1.1 p.2, ordinary unweighted natural density; and standard positivity
and formula on [1,2] for the Dickman function. These do not assert anything
about the shift map or the multiplicity of its fibers. -/
structure JointDickmanPremises where
  rho : ℝ → ℝ
  rhoPos : 0 < rho 3
  rhoFormula : rho (5/4) = 1 - Real.log (5/4)
  marginal : ∀ a : ℝ, 0 < a → a < 1 →
    Tendsto (fun X : ℕ => (marginalCount a X : ℝ) / X) atTop (𝓝 (rho (1/a)))
  joint : ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
    Tendsto (fun X : ℕ => (jointCount a b X : ℝ) / X) atTop (𝓝 (rho (1/a) * rho (1/b)))

theorem goodCount_partition (X : ℕ) :
    goodCount X + jointCount (1/3) (4/5) X = marginalCount (1/3) X := by
  classical
  unfold goodCount jointCount marginalCount
  let S := (range (X+1)).filter (lowGPF (1/3))
  let A := S.filter (fun n : ℕ => (n : ℝ)^(4/5 : ℝ) < ((n+1).maxPrimeFac : ℝ))
  let B := S.filter (fun n : ℕ => ((n+1).maxPrimeFac : ℝ) ≤ (n : ℝ)^(4/5 : ℝ))
  have hA : (range (X+1)).filter goodGPF = A := by ext n; simp [A,S,goodGPF,and_assoc]
  have hB : (range (X+1)).filter (jointGPF (1/3) (4/5)) = B := by ext n; simp [B,S,jointGPF,and_assoc]
  rw [hA,hB]
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by intro n hn hm; simp [A,B] at hn hm; exact (not_lt_of_ge hm.2 hn.2))
  have hU : A ∪ B = S := by
    ext n; simp only [mem_union,A,B,mem_filter]; constructor
    · rintro (⟨hs,_⟩|⟨hs,_⟩); exact hs; exact hs
    · intro hs; rcases lt_or_ge ((n : ℝ)^(4/5 : ℝ)) ((n+1).maxPrimeFac : ℝ) with h|h
      · exact Or.inl ⟨hs,h⟩
      · exact Or.inr ⟨hs,h⟩
  rw [← Finset.card_union_of_disjoint hAB,hU]

theorem goodCount_tendsto (hD : JointDickmanPremises) :
    Tendsto (fun X : ℕ => (goodCount X : ℝ)/X) atTop
      (𝓝 (hD.rho 3 * Real.log (5/4))) := by
  have hm := hD.marginal (1/3) (by norm_num) (by norm_num)
  have hj := hD.joint (1/3) (4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := hm.sub hj
  norm_num [hD.rhoFormula] at h
  have he : hD.rho 3 - hD.rho 3 * (1-Real.log (5/4)) = hD.rho 3 * Real.log (5/4) := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards with X
  have hp := congrArg (fun n : ℕ => (n : ℝ)) (goodCount_partition X)
  push_cast at hp
  rw [← hp, add_div, add_sub_cancel_right]

/-- A candidate p,n with explicitly bounded exponents; thresholds are real
powers so their relation to the source law is literal. -/
def doubleCandidate (X p n : ℕ) : Prop :=
    p.Prime ∧ (X:ℝ)^(1/4:ℝ) < p ∧ (p:ℝ) ≤ (X:ℝ)^(1/3:ℝ) ∧
    (X:ℝ)^(5/8:ℝ) ≤ n ∧ p*(n+1) ≤ X ∧ goodGPF n

private theorem candidate_bounds {X p n : ℕ} (hX : 1 ≤ X) (h : doubleCandidate X p n) :
    n.maxPrimeFac < p ∧ (X:ℝ)^(1/2:ℝ) < ((n+1).maxPrimeFac : ℝ) := by
  rcases h with ⟨hp,hpL,hpU,hnL,hpn,hg⟩
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hnp : (n:ℝ)*(p:ℝ) ≤ X := by
    exact_mod_cast (show n*p≤X by nlinarith)
  have hnr : (n:ℝ) ≤ (X:ℝ)^(3/4:ℝ) := by
    by_contra! hbad
    have hb := mul_lt_mul_of_pos_right hbad hp0
    have hc := mul_lt_mul_of_pos_left hpL (Real.rpow_pos_of_pos hX0 (3/4:ℝ))
    have he : (X:ℝ)^(3/4:ℝ) * (X:ℝ)^(1/4:ℝ) = (X:ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    nlinarith
  have hpow := Real.rpow_le_rpow hn0 hnr (show 0≤(1/3:ℝ) by norm_num)
  rw [← Real.rpow_mul hX0.le] at hpow
  norm_num at hpow
  constructor
  · exact_mod_cast (lt_of_le_of_lt (hg.1.2.trans hpow) hpL)
  · have hh := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le _) hnL (by norm_num : 0≤(4/5:ℝ))
    rw [← Real.rpow_mul hX0.le] at hh
    norm_num at hh
    exact hh.trans_lt hg.2

private theorem candidate_prime_lt_q {X p n : ℕ} (hX : 1 ≤ X) (h : doubleCandidate X p n) :
    p < (n+1).maxPrimeFac := by
  have hb := candidate_bounds hX h
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hh := Real.rpow_le_rpow_of_exponent_le h1 (show (1/3:ℝ)≤1/2 by norm_num)
  exact_mod_cast (h.2.2.1.trans hh |>.trans_lt hb.2)

private theorem candidate_q_sq {X p n : ℕ} (hX : 1 ≤ X) (h : doubleCandidate X p n) :
    X < ((n+1).maxPrimeFac)^2 := by
  have hb := (candidate_bounds hX h).2
  have hX0 : 0 ≤ (X:ℝ) := by positivity
  have hs : ((X:ℝ)^(1/2:ℝ))^2 = X := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hn : 0 ≤ (X:ℝ)^(1/2:ℝ) := Real.rpow_nonneg hX0 _
  exact_mod_cast (show (X:ℝ) < ((n+1).maxPrimeFac : ℝ)^2 by nlinarith)

/-- The two preimages are genuinely different: their greatest primes p,q
are distinct. -/
theorem candidate_double {X p n : ℕ} (hX : 1 ≤ X) (h : doubleCandidate X p n) :
    2 ≤ coeff (p*(n+1)) := by
  let q := (n+1).maxPrimeFac
  have hp := h.1
  have hng : 2 ≤ n := h.2.2.2.2.2.1.1
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
  have hpq : p < q := candidate_prime_lt_q hX h
  have hqD : q ∣ p*(n+1) := dvd_mul_of_dvd_right Nat.maxPrimeFac_dvd _
  have hkpos : 0 < p*(n+1) := Nat.mul_pos hp.pos (by omega)
  let v := p*(n+1)/q
  have hv : q*v = p*(n+1) := by rw [mul_comm]; exact Nat.div_mul_cancel hqD
  have hvL : 2 ≤ v := by
    obtain ⟨w,hw⟩ := Nat.maxPrimeFac_dvd (n := n+1)
    change n+1=q*w at hw
    have hwpos : 0<w := by
      by_contra! hbad
      have he : w=0 := by omega
      rw [he,mul_zero] at hw
      omega
    have he : v = p*w := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [hv,hw]; ac_rfl
    rw [he]; nlinarith [hp.two_le]
  have hvU : v < q := by
    have hsq := candidate_q_sq hX h
    have hkX := h.2.2.2.2.1
    by_contra! hn
    have hh := Nat.mul_le_mul_left q hn
    rw [hv] at hh
    nlinarith
  have hpP : (p*n).maxPrimeFac = p := by
    rw [Nat.maxPrimeFac_mul hp.ne_zero (by omega),hp.maxPrimeFac_eq_self,max_eq_left (candidate_bounds hX h).1.le]
  have hqP : (q*(v-1)).maxPrimeFac = q := by
    rw [Nat.maxPrimeFac_mul hq.ne_zero (by omega),hq.maxPrimeFac_eq_self,max_eq_left]
    exact (Nat.maxPrimeFac_le.trans (by omega))
  have hk1 : shifted (p*n) = p*(n+1) := by rw [shifted,hpP]; ring
  have hk2 : shifted (q*(v-1)) = p*(n+1) := by
    rw [shifted,hqP,← hv]; have he : v-1+1=v := by omega
    rw [← Nat.mul_succ]; change q*(v-1+1)=q*v; rw [he]
  have hne : p*n ≠ q*(v-1) := by intro he; rw [he,hqP] at hpP; omega
  unfold coeff
  have hm1 : p*n ∈ (Ico 1 (p*(n+1)+1)).filter (fun m => shifted m = p*(n+1)) := by
    simp only [mem_filter,mem_Ico]; exact ⟨⟨Nat.mul_pos hp.pos (by omega),by nlinarith [hp.pos]⟩,hk1⟩
  have hm2 : q*(v-1) ∈ (Ico 1 (p*(n+1)+1)).filter (fun m => shifted m = p*(n+1)) := by
    simp only [mem_filter,mem_Ico]; exact ⟨⟨Nat.mul_pos hq.pos (by omega),(shifted_ge _).trans_eq hk2 |>.trans_lt (by omega)⟩,hk2⟩
  have hs : {p*n,q*(v-1)} ⊆ (Ico 1 (p*(n+1)+1)).filter (fun m => shifted m = p*(n+1)) := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl; exact hm1; exact hm2
  simpa [hne] using card_le_card hs

/-- The selected candidate pairs are injective. For a common k, its greatest
prime q exceeds sqrt X. Two different candidate primes p,p' would make the
product q*p*p' divide k and exceed X. -/
theorem candidate_injective {X p n p' n' : ℕ} (hX : 1 ≤ X)
    (h : doubleCandidate X p n) (h' : doubleCandidate X p' n')
    (he : p*(n+1)=p'*(n'+1)) : p=p' ∧ n=n' := by
  let q := (n+1).maxPrimeFac
  have hp := h.1
  have hp' := h'.1
  have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt (by have := h.2.2.2.2.2.1.1; omega)
  have hpq := candidate_prime_lt_q hX h
  have hpq' := candidate_prime_lt_q hX h'
  have hP : (p*(n+1)).maxPrimeFac = q := by
    rw [Nat.maxPrimeFac_mul hp.ne_zero (by omega),hp.maxPrimeFac_eq_self,max_eq_right hpq.le]
  have hP' : (p'*(n'+1)).maxPrimeFac = (n'+1).maxPrimeFac := by
    rw [Nat.maxPrimeFac_mul hp'.ne_zero (by omega),hp'.maxPrimeFac_eq_self,max_eq_right hpq'.le]
  have hqeq : q = (n'+1).maxPrimeFac := by rw [← hP,he,hP']
  rw [← hqeq] at hpq'
  have hpEq : p=p' := by
    by_contra hne
    have hpp'D : p*p' ∣ p*(n+1) := Nat.Prime.dvd_mul_of_dvd_ne hne hp hp'
      (dvd_mul_right _ _) (he ▸ dvd_mul_right p' (n'+1))
    have hqD : q ∣ p*(n+1) := dvd_mul_of_dvd_right Nat.maxPrimeFac_dvd _
    have hcop1 : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (ne_of_gt hpq)
    have hcop2 : Nat.Coprime q p' := (Nat.coprime_primes hq hp').mpr (ne_of_gt hpq')
    have hprod := (hcop1.mul_right hcop2).mul_dvd_of_dvd_of_dvd hqD hpp'D
    have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega)) hprod
    have hleX : q*(p*p') ≤ X := hle.trans h.2.2.2.2.1
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
    have hL := h.2.1
    have hL' := h'.2.1
    have hqL : (X:ℝ)^(1/2:ℝ) < q := (candidate_bounds hX h).2
    have hR : (X:ℝ)^(1/4:ℝ) * (X:ℝ)^(1/4:ℝ) = (X:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hR2 : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/2:ℝ) = (X:ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hpp : (X:ℝ)^(1/2:ℝ) < (p:ℝ)*(p':ℝ) := by
      rw [← hR]
      exact mul_lt_mul hL hL'.le (Real.rpow_pos_of_pos hX0 _) (by positivity)
    have hPP : (X:ℝ) < (q:ℝ)*((p:ℝ)*(p':ℝ)) := by
      rw [← hR2]
      exact mul_lt_mul hqL hpp.le (Real.rpow_pos_of_pos hX0 _) (by positivity)
    exact (not_lt_of_ge (by exact_mod_cast hleX)) hPP
  subst p'
  exact ⟨rfl,by have := Nat.eq_of_mul_eq_mul_left hp.pos he; omega⟩

noncomputable def candidateFiber (X p : ℕ) : Finset ℕ := by
  classical
  exact (range (X/p)).filter (fun n => (X:ℝ)^(5/8:ℝ) ≤ (n:ℝ) ∧ goodGPF n)

theorem mem_candidateFiber {X p n : ℕ} (hp : p ∈ primeBand X (1/4) (1/3))
    (hn : n ∈ candidateFiber X p) : doubleCandidate X p n := by
  rw [mem_primeBand] at hp
  classical
  simp only [candidateFiber,mem_filter,mem_range] at hn
  have hL : (X:ℝ)^(1/4:ℝ)<(p:ℝ) := by
    have hc := Nat.lt_floor_add_one ((X:ℝ)^(1/4:ℝ))
    exact hc.trans_le (by exact_mod_cast (show powFloor X (1/4)+1 ≤ p by omega))
  have hU : (p:ℝ)≤(X:ℝ)^(1/3:ℝ) := by
    exact (show (p:ℝ)≤(powFloor X (1/3):ℝ) by exact_mod_cast hp.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have hk : p*(n+1)≤X := by
    calc
      p*(n+1) ≤ p*(X/p) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  exact ⟨hp.2.2,hL,hU,hn.2.1,hk,hn.2.2⟩

theorem candidate_count_le_doubles {X : ℕ} (hX : 1 ≤ X) :
    ∑ p ∈ primeBand X (1/4) (1/3), (candidateFiber X p).card ≤ doubleCount X := by
  classical
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun a : Sigma (fun _ : ℕ => ℕ) => a.1*(a.2+1))
  · intro a ha
    simp only [Finset.mem_coe,mem_sigma] at ha
    have h := mem_candidateFiber ha.1 ha.2
    simp only [Finset.mem_coe,mem_filter,mem_range]
    exact ⟨by have := h.2.2.2.2.1; omega,candidate_double hX h⟩
  · intro a ha b hb he
    simp only [Finset.mem_coe,mem_sigma] at ha hb
    obtain ⟨h1,h2⟩ := candidate_injective hX (mem_candidateFiber ha.1 ha.2) (mem_candidateFiber hb.1 hb.2) he
    cases a; cases b; cases h1; cases h2; rfl

private theorem candidateFiber_card_lower {X p : ℕ} (hp : 0 < X/p) :
    (goodCount (X/p-1) : ℝ) ≤ (candidateFiber X p).card + (X:ℝ)^(5/8:ℝ) + 1 := by
  classical
  let A := (range (X/p)).filter goodGPF
  let B := A.filter (fun n : ℕ => (n:ℝ)<(X:ℝ)^(5/8:ℝ))
  have hA : goodCount (X/p-1)=A.card := by
    unfold goodCount A
    rw [Nat.sub_add_cancel (show 1≤X/p by omega)]
  have hU : A = candidateFiber X p ∪ B := by
    ext n; simp only [A,B,candidateFiber,mem_union,mem_filter,mem_range]
    constructor
    · rintro ⟨hn,hg⟩; rcases le_or_gt ((X:ℝ)^(5/8:ℝ)) n with h|h
      · exact Or.inl ⟨hn,h,hg⟩
      · exact Or.inr ⟨⟨hn,hg⟩,h⟩
    · rintro (⟨hn,_,hg⟩|⟨⟨hn,hg⟩,_⟩); exact ⟨hn,hg⟩; exact ⟨hn,hg⟩
  have hB : B ⊆ range (powFloor X (5/8)+1) := by
    intro n hn
    simp only [B,mem_filter] at hn
    simp only [mem_range]
    have hh : n≤powFloor X (5/8) := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mpr hn.2.le
    omega
  have hBc := card_le_card hB
  rw [card_range] at hBc
  have hc := (card_union_le (candidateFiber X p) B).trans (Nat.add_le_add_left hBc _)
  rw [hA,hU]
  have hc' : ((candidateFiber X p ∪ B).card:ℝ)≤(candidateFiber X p).card+(powFloor X (5/8):ℝ)+1 := by exact_mod_cast hc
  have hf : (powFloor X (5/8):ℝ)≤(X:ℝ)^(5/8:ℝ) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  linarith

/-- Real quotient bounds for the integer endpoint used in each prime fiber. -/
private theorem div_bounds {X p : ℕ} (hp : 0 < p) :
    (X:ℝ)/(p:ℝ) < (X/p:ℕ)+1 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  apply (div_lt_iff₀ hp0).2
  have hm := Nat.mod_lt X hp
  have he := Nat.mod_add_div X p
  have hm' : ((X%p:ℕ):ℝ)<(p:ℝ) := by exact_mod_cast hm
  have he' : ((X%p:ℕ):ℝ)+(p:ℝ)*(X/p:ℕ)=(X:ℝ) := by exact_mod_cast he
  nlinarith

private theorem quot_lower_power {X p : ℕ} (hX : 1 ≤ X)
    (hp : p ∈ primeBand X (1/4) (1/3)) :
    (X:ℝ)^(2/3:ℝ) ≤ (X:ℝ)/(p:ℝ) := by
  have hp' := mem_primeBand.mp hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp'.2.2.pos
  have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hpU : (p:ℝ)≤(X:ℝ)^(1/3:ℝ) :=
    (show (p:ℝ)≤(powFloor X (1/3):ℝ) by exact_mod_cast hp'.2.1).trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
  apply (le_div_iff₀ hp0).2
  calc
    (X:ℝ)^(2/3:ℝ)*(p:ℝ) ≤ (X:ℝ)^(2/3:ℝ)*(X:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_left hpU (Real.rpow_nonneg hX0.le _)
    _ = X := by rw [← Real.rpow_add hX0]; norm_num

/-- Uniform per-prime lower bound. Keeping only a fixed fraction of the joint
asymptotic leaves ample room for rounding and the deleted small prefix. -/
theorem candidateFiber_uniform_lower (hD : JointDickmanPremises) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ primeBand X (1/4) (1/3),
      (hD.rho 3 * Real.log (5/4))/4 * ((X:ℝ)/(p:ℝ)) ≤ (candidateFiber X p).card := by
  let c := hD.rho 3 * Real.log (5/4)
  have hc : 0<c := mul_pos hD.rhoPos (Real.log_pos (by norm_num))
  have he := (goodCount_tendsto hD).eventually_const_le (show c/2<c by linarith)
  obtain ⟨T0,hT0⟩ := eventually_atTop.1 he
  have hpow : Tendsto (fun X : ℕ => (X:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlarge := hpow.eventually_ge_atTop ((T0:ℝ)+3)
  have hlarge' := hpow.eventually_ge_atTop (8*(1+c)/c)
  have hsmall : Tendsto (fun X : ℕ => (X:ℝ)^(-(1/24):ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall' := hsmall.eventually_lt_const (show 0<c/8 by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ),hlarge,hlarge',hsmall'] with X hX hXbig hXbig' hXsmall
  intro p hp
  have hp0 := (mem_primeBand.mp hp).2.2.pos
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hQ := div_bounds (X:=X) hp0
  have hpowQ := quot_lower_power hX hp
  have hYge : (T0:ℝ)+2 < (X/p:ℕ) := by linarith
  have hYpos : 0<X/p := by
    have hh : (0:ℝ)<(X/p:ℕ) := by
      have ht : (0:ℝ)≤ T0 := by positivity
      linarith
    exact_mod_cast hh
  have hYcast : ((X/p-1:ℕ):ℝ) = (X/p:ℕ) - 1 := by
    rw [Nat.cast_sub (show 1≤X/p by omega)]; norm_num
  have hT : T0 ≤ X/p-1 := by
    have hh : (T0:ℝ)≤((X/p-1:ℕ):ℝ) := by rw [hYcast]; linarith
    exact_mod_cast hh
  have hgood := hT0 (X/p-1) hT
  have hTpos : 0<((X/p-1:ℕ):ℝ) := by rw [hYcast]; linarith
  have hGoodMul : (c/2)*((X/p-1:ℕ):ℝ) ≤ (goodCount (X/p-1):ℝ) := (le_div_iff₀ hTpos).mp hgood
  have hCard := candidateFiber_card_lower hYpos
  have hE : (X:ℝ)^(5/8:ℝ) ≤ (c/8)*(X:ℝ)^(2/3:ℝ) := by
    have hR : (X:ℝ)^(5/8:ℝ)/(X:ℝ)^(2/3:ℝ)=(X:ℝ)^(-(1/24):ℝ) := by rw [← Real.rpow_sub hX0]; norm_num
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hX0 _)).mp (by rw [hR]; exact hXsmall.le)
  have hE2 : 1+c ≤ (c/8)*(X:ℝ)^(2/3:ℝ) := by
    have htmp := (div_le_iff₀ hc).mp hXbig'
    nlinarith
  have hE3 : (X:ℝ)^(5/8:ℝ)+1+c ≤ c/4*((X:ℝ)/(p:ℝ)) := by
    have hb := mul_le_mul_of_nonneg_left hpowQ (show 0≤c/4 by positivity)
    linarith
  rw [hYcast] at hGoodMul
  have hQ2 : (c/2)*((X:ℝ)/(p:ℝ)-2) ≤ (c/2)*((X/p:ℕ)-1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Positive lower natural density of exponents with at least two distinct
preimages under n ↦ n+P⁺(n). The constants are intentionally not sharp. -/
theorem double_density_of_joint_dickman (hP : PrimeEstimates) (hD : JointDickmanPremises) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop, ε≤(doubleCount X:ℝ)/X := by
  let c := hD.rho 3 * Real.log (5/4)
  have hc : 0<c := mul_pos hD.rhoPos (Real.log_pos (by norm_num))
  let L := Real.log (4/3)
  have hL : 0<L := Real.log_pos (by norm_num)
  have hlim := prime_band_tendsto hP (a:=(1/4:ℝ)) (b:=1/3) (by norm_num) (by norm_num)
  have hlim' : Tendsto (fun X : ℕ => ∑ p ∈ primeBand X (1/4) (1/3), (p:ℝ)⁻¹) atTop (𝓝 L) := by
    convert hlim using 2; norm_num [L]
  have he := hlim'.eventually_const_le (show L/2<L by linarith)
  refine ⟨c*L/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),candidateFiber_uniform_lower hD,he] with X hX hF hsum
  have hX0 : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hcard := candidate_count_le_doubles hX
  have hcard' : (∑ p ∈ primeBand X (1/4) (1/3), ((candidateFiber X p).card:ℝ)) ≤ doubleCount X := by exact_mod_cast hcard
  have hsumF : ∑ p ∈ primeBand X (1/4) (1/3), c/4*((X:ℝ)/(p:ℝ)) ≤
      ∑ p ∈ primeBand X (1/4) (1/3), ((candidateFiber X p).card:ℝ) := sum_le_sum (by intro p hp; exact hF p hp)
  have heq : ∑ p ∈ primeBand X (1/4) (1/3), c/4*((X:ℝ)/(p:ℝ)) =
      (c/4*(X:ℝ)) * ∑ p ∈ primeBand X (1/4) (1/3), (p:ℝ)⁻¹ := by
    rw [mul_sum]; apply sum_congr rfl; intro p hp; simp only [div_eq_mul_inv]
    ring
  rw [heq] at hsumF
  apply (le_div_iff₀ hX0).2
  have hprod := mul_le_mul_of_nonneg_left hsum (show 0≤c/4*(X:ℝ) by positivity)
  linarith only [hcard',hsumF,hprod]

end ErdosGPF
