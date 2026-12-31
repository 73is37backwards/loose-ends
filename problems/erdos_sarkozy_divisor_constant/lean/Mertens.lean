module
public import problems.erdos_sarkozy_divisor_constant.lean.MertensWeighted
public import problems.erdos_sarkozy_divisor_constant.lean.Euler
public import problems.erdos_sarkozy_divisor_constant.lean.ShiftedHarmonic
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedMass
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Topology

theorem harmonic_log_lower (n:ℕ) : log ((n:ℝ)+1)≤∑ p∈Icc 1 n,(1:ℝ)/p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (show 1≤n+1 by omega)]
    have hp : (0:ℝ)<n+1 := by positivity
    have hpp : (0:ℝ)<n+1+1 := by positivity
    have H:=Real.log_le_sub_one_of_pos (div_pos hpp hp)
    rw [log_div hpp.ne' hp.ne'] at H
    have he : ((n:ℝ)+1+1)/(n+1)-1=1/(n+1) := by field_simp; ring
    rw [he] at H
    push_cast
    linarith

theorem mertens_lower {n:ℕ} (hn:2≤n) : ell n≤primeHarmonic n+2 := by
  have hnlog:0<log (n:ℝ):=log_pos (by exact_mod_cast (show 1<n by omega))
  have hA : log (n:ℝ) ≤ ∑p∈Icc 1 n,(1:ℝ)/p := by
    exact (log_le_log (by positivity) (by linarith : (n:ℝ)≤n+1)).trans (harmonic_log_lower n)
  have he := weighted_harmonic_le n (fun _=>1) (fun _ _=>zero_le_one)
  simp only [prod_const,one_pow] at he
  have hh := hA.trans he
  unfold ell
  refine (log_le_log hnlog hh).trans ?_
  rw [Real.log_prod (fun p hp=>by
    have hp':(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hpp : 0<(p:ℝ)-1 := by linarith
    exact ne_of_gt (show 0<1+1/((p:ℝ)-1) by positivity))]
  calc
    _≤∑p∈n.primesLE,1/((p:ℝ)-1) := by
      apply sum_le_sum
      intro p hp
      have hp':(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have hpp : 0<(p:ℝ)-1 := by linarith
      have H:=log_le_sub_one_of_pos (show 0<1+1/((p:ℝ)-1) by positivity)
      linarith
    _≤_ := shifted_harmonic_le n.primesLE (N:=n) (fun p hp=>⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩)

theorem reciprocal_sq_bound (n:ℕ) (hn:2≤n) : ∑p∈n.primesLE,(1:ℝ)/(p:ℝ)^2≤1 := by
  have hsub : n.primesLE⊆Ioc 1 n := by
    intro p hp
    exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_lt,(Nat.mem_primesLE.mp hp).1⟩
  calc
    _≤∑ p∈Ioc 1 n,(1:ℝ)/(p:ℝ)^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _≤1 := by
      have H:=sum_Ioc_inv_sq_le_sub (α:=ℝ) (by decide : (1:ℕ)≠0) (show 1≤n by omega)
      simpa [one_div] using H.trans (sub_le_self _ (by positivity : 0≤(n:ℝ)⁻¹))

theorem harmonic_normalizer_upper {n:ℕ} (hn:2≤n) :
    log (normalizer n.primesLE (fun _=>1)) ≤ ell n+log (4+(log (2:ℝ))⁻¹)+log 2 := by
  classical
  let P:=n.primesLE
  let r : ℕ→ℝ:=fun _=>1
  let w:=profileTilted r
  let F : Finset ℕ→ℝ := fun U=>∑ p∈U,log (p:ℝ)
  have hp : ∀p∈P,Nat.Prime p := fun p hp=>(Nat.mem_primesLE.mp hp).2
  have hw : ∀p∈P,0≤w p ∧ w p≤1 := profileTilted_bounds (fun p h=>(hp p h).pos) (fun _ _=>zero_lt_one)
  have hF : ∀U⊆P,0≤F U := fun U hU=>sum_nonneg (fun p h=>log_nonneg (by exact_mod_cast (hp p (hU h)).one_lt.le))
  have hlog:0<log (n:ℝ):=log_pos (by exact_mod_cast (show 1<n by omega))
  have hExp : expectation P w F≤2*log (n:ℝ) := by
    unfold F
    rw [expectation_selected_sum]
    calc
      _≤primeLogHarmonic n := by
        unfold primeLogHarmonic
        apply sum_le_sum
        intro p hpP
        have hp' : (0:ℝ)<p := by exact_mod_cast (hp p hpP).pos
        have hpLog : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (hp p hpP).one_lt.le)
        have hw' : w p≤1/(p:ℝ) := by
          unfold w profileTilted r
          exact div_le_div_of_nonneg_left zero_le_one hp' (by linarith)
        simpa [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hw' hpLog
      _≤_ := weighted_prime_harmonic_le hn
  let G:Finset ℕ→Prop := fun U=>F U<4*log (n:ℝ)
  have hb : 0<4*log (n:ℝ):=by positivity
  have hbad : eventMass P w (fun U=>¬G U)≤(1:ℝ)/2 := by
    simpa [G, not_lt] using (eventMass_markov P w F hw hF hb).trans (by
      apply (div_le_iff₀ hb).mpr
      linarith)
  have hGood : (1:ℝ)/2≤eventMass P w G := by
    have h := eventMass_compl P w G
    linarith
  have hG : ∀U⊆P,G U→primeProduct U≤n^4 ∧ primeProduct U∈(Set.univ:Set ℕ) ∧ ∑p∈U,log (r p)≤0 := by
    intro U hU h
    have hpr : ∀p∈U,Nat.Prime p := fun p h=>hp p (hU h)
    have hPpos : 0 < (primeProduct U:ℝ) := by exact_mod_cast primeProduct_pos hpr
    have H : log (primeProduct U:ℝ)=F U := by
      rw [primeProduct,Nat.cast_prod,Real.log_prod (fun p h=>by exact_mod_cast (hpr p h).ne_zero)]
    have hlg : log (primeProduct U:ℝ)<log ((n:ℝ)^4) := by
      rw [log_pow,H]
      simpa [G] using h
    have hle : (primeProduct U:ℝ) < (n:ℝ)^4 := (log_lt_log_iff hPpos (by positivity)).mp hlg
    exact ⟨by exact_mod_cast hle.le,Set.mem_univ _,by simp [r]⟩
  have hZ := tilted_harmonic_lower (n:=n^4) (K:=0) Set.univ P r G hp (fun _ _=>zero_lt_one) hG hGood
  have hh := H_log_bound (Set.univ:Set ℕ) (n^4)
  push_cast at hh
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hHpos : 0<H (Set.univ:Set ℕ) (n^4) := by
    have hHar := harmonic_log_lower (n^4)
    have hp : (1:ℝ)<(↑(n^4):ℝ)+1 := by
      have Hn : 0<n^4 := by positivity
      have HnR : (0:ℝ)<↑(n^4) := by exact_mod_cast Hn
      linarith
    have hp' := log_pos hp
    unfold H
    simpa using hp'.trans_le hHar
  have hlog2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have hl2 : log (2:ℝ)≤log (n:ℝ) := log_le_log (by norm_num) (by exact_mod_cast hn)
  have hInv : (1:ℝ) ≤ (log (2:ℝ))⁻¹ * log (n:ℝ) := by
    rw [inv_mul_eq_div]
    exact (one_le_div hlog2).mpr hl2
  have hHle : H (Set.univ:Set ℕ) (n^4) ≤ (4+(log (2:ℝ))⁻¹)*log (n:ℝ) := by rw [add_mul]; linarith [hh,hInv]
  have H := log_le_log hHpos hHle
  rw [log_mul (show 4+(log (2:ℝ))⁻¹≠0 by positivity) hlog.ne'] at H
  unfold ell
  dsimp [P,r] at hZ
  linarith

theorem mertens_upper {n:ℕ} (hn:2≤n) :
    primeHarmonic n≤ell n+log (4+(log (2:ℝ))⁻¹)+log 2+1 := by
  have hZ := log_normalizer_ge (P:=n.primesLE) (r:=fun _=>1)
    (fun p h=>(Nat.mem_primesLE.mp h).2.pos) (fun _ _=>zero_lt_one)
  have hsq := reciprocal_sq_bound n hn
  have hdiff : primeHarmonic n≤(∑p∈n.primesLE,profileTilted (fun _=>1) p)+∑p∈n.primesLE,(1:ℝ)/(p:ℝ)^2 := by
    unfold primeHarmonic
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp' : 0<(p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    unfold profileTilted
    field_simp
    linarith
  linarith [harmonic_normalizer_upper hn]

theorem publishedMertens_proved : PublishedMertens := by
  constructor
  · let C := log (4+(log (2:ℝ))⁻¹)+log 2+3
    have h2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have h4 : 0≤log (4+(log (2:ℝ))⁻¹) := log_nonneg (by linarith [inv_nonneg.mpr h2.le])
    refine ⟨C,by dsimp [C]; linarith,?_⟩
    intro n hn
    rw [abs_le]
    dsimp [C]
    constructor <;> linarith [mertens_lower hn,mertens_upper hn]
  · exact ⟨2,by norm_num,fun _ hn=>weighted_prime_harmonic_le hn⟩

#print axioms publishedMertens_proved
end ErdosSarkozySharp
