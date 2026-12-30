module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Squarefree
public import problems.erdos_0983.lean.Core
public import problems.erdos_0983.lean.Parameters
public import problems.erdos_0983.lean.PrimeBand

@[expose] public section

namespace Erdos983Intermediate
open Finset

/-- Two disjoint cofactor supports each of size s give a finite lower-bound
construction. The only products retained are one cofactor times one prime
in T, and all primes in their supports are removed from the singleton class. -/
theorem double_cofactor_lower {n s t : ℕ} (P Q T : Finset ℕ)
    (hs : 0 < s) (ht : 0 < t)
    (hP : P ⊆ n.primesLE) (hQ : Q ⊆ n.primesLE) (hT : T ⊆ n.primesLE)
    (hPQ : Disjoint P Q) (hPT : Disjoint P T) (hQT : Disjoint Q T)
    (hPc : P.card = s) (hQc : Q.card = s) (hTc : T.card = t + 2*s)
    (hProdP : ∀ q ∈ T, (∏ p ∈ P, p)*q ≤ n)
    (hProdQ : ∀ q ∈ T, (∏ p ∈ Q, p)*q ≤ n) :
    4*s < f (n.primeCounting+t) n := by
  classical
  let bP := ∏ p ∈ P, p
  let bQ := ∏ p ∈ Q, p
  let R := n.primesLE \ (P ∪ Q ∪ T)
  let X := T.image (bP*·)
  let Y := T.image (bQ*·)
  let A := R ∪ X ∪ Y
  have hpP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hP hp)).2
  have hpQ : ∀ p ∈ Q, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hQ hp)).2
  have hpT : ∀ p ∈ T, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp (hT hp)).2
  have hbP : 0 < bP := Finset.prod_pos (fun p hp => (hpP p hp).pos)
  have hbQ : 0 < bQ := Finset.prod_pos (fun p hp => (hpQ p hp).pos)
  have hPF : bP.primeFactors = P := Nat.primeFactors_prod hpP
  have hQF : bQ.primeFactors = Q := Nat.primeFactors_prod hpQ
  have hPX : ∀ q ∈ T, (bP*q).primeFactors = P ∪ {q} := by
    intro q hq
    rw [Nat.primeFactors_mul hbP.ne' (hpT q hq).ne_zero,hPF,Nat.Prime.primeFactors (hpT q hq)]
  have hQY : ∀ q ∈ T, (bQ*q).primeFactors = Q ∪ {q} := by
    intro q hq
    rw [Nat.primeFactors_mul hbQ.ne' (hpT q hq).ne_zero,hQF,Nat.Prime.primeFactors (hpT q hq)]
  have hXc : X.card = T.card := by
    exact Finset.card_image_of_injective _ (fun a b hab => (Nat.eq_of_mul_eq_mul_left hbP hab))
  have hYc : Y.card = T.card := by
    exact Finset.card_image_of_injective _ (fun a b hab => (Nat.eq_of_mul_eq_mul_left hbQ hab))
  have hRprime : ∀ r ∈ R, Nat.Prime r := fun r hr => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hr).1).2
  have hPne : P.Nonempty := Finset.card_pos.mp (hPc ▸ hs)
  have hQne : Q.Nonempty := Finset.card_pos.mp (hQc ▸ hs)
  obtain ⟨p,hp⟩ := hPne
  obtain ⟨q,hq⟩ := hQne
  have hRX : Disjoint R X := by
    apply Finset.disjoint_left.mpr
    intro a haR haX
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haX
    have H := hPX j hj
    rw [hja,Nat.Prime.primeFactors (hRprime a haR)] at H
    have hap : p ∈ ({a} : Finset ℕ) := H.symm ▸ Finset.mem_union_left _ hp
    have he := Finset.mem_singleton.mp hap
    rw [← he] at haR
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hRY : Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro a haR haY
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haY
    have H := hQY j hj
    rw [hja,Nat.Prime.primeFactors (hRprime a haR)] at H
    have hap : q ∈ ({a} : Finset ℕ) := H.symm ▸ Finset.mem_union_left _ hq
    have he := Finset.mem_singleton.mp hap
    rw [← he] at haR
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro a haX haY
    obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp haX
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haY
    have H := hPX i hi
    have J := hQY j hj
    rw [hia] at H
    rw [hja] at J
    have hpJ : p ∈ Q ∪ {j} := (H.symm.trans J) ▸ Finset.mem_union_left _ hp
    rcases Finset.mem_union.mp hpJ with hpQ'|hpj
    · exact Finset.disjoint_left.mp hPQ hp hpQ'
    · exact Finset.disjoint_left.mp hPT hp (Finset.mem_singleton.mp hpj ▸ hj)
  have hPQT : Disjoint (P ∪ Q) T := Finset.disjoint_union_left.mpr ⟨hPT,hQT⟩
  have hU : P ∪ Q ∪ T ⊆ n.primesLE := Finset.union_subset (Finset.union_subset hP hQ) hT
  have hUc : (P ∪ Q ∪ T).card = 2*s + T.card := by
    rw [Finset.card_union_of_disjoint hPQT,Finset.card_union_of_disjoint hPQ,hPc,hQc]
    omega
  have hRc : R.card + (2*s+T.card) = n.primeCounting := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hU,hUc]
    have H := Finset.card_le_card hU
    rw [hUc,Nat.primesLE_card_eq_primeCounting] at H
    rw [Nat.primesLE_card_eq_primeCounting]
    omega
  have hAc : A.card = n.primeCounting+t := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRY,hXY⟩),
      Finset.card_union_of_disjoint hRX,hXc,hYc]
    omega
  have hA : A ⊆ Icc 1 n := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_Icc.mpr ⟨(hRprime a ha).pos,(Nat.mem_primesLE.mp (Finset.mem_sdiff.mp ha).1).1⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hbP (hpT j hj).pos,hProdP j hj⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hbQ (hpT j hj).pos,hProdQ j hj⟩
  by_contra! hle
  obtain ⟨E,hEc,_,hE⟩ := f_attains (show n.primeCounting<n.primeCounting+t by omega) A hA hAc
  let J := T ∩ E
  let R' := R ∩ E
  let X' := J.image (bP*·)
  let Y' := J.image (bQ*·)
  have hX'c : X'.card = J.card := Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hbP hab)
  have hY'c : Y'.card = J.card := Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hbQ hab)
  have hR'E : R' ⊆ E := Finset.inter_subset_right
  have hJE : J ⊆ E := Finset.inter_subset_right
  have hRJ : Disjoint R' J := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2
      (Finset.mem_union_right _ (Finset.mem_inter.mp hb).1)
  have hbase := Finset.card_le_card (Finset.union_subset hR'E hJE)
  rw [Finset.card_union_of_disjoint hRJ] at hbase
  let F := A.filter (fun a => a.primeFactors ⊆ E)
  have hR' : ∀ a ∈ F, a ∈ R → a ∈ R' := by
    intro a ha haR
    have H := (Finset.mem_filter.mp ha).2
    rw [Nat.Prime.primeFactors (hRprime a haR)] at H
    exact Finset.mem_inter.mpr ⟨haR,H (Finset.mem_singleton_self _)⟩
  have hX' : ∀ a ∈ F, a ∈ X → P ⊆ E ∧ a ∈ X' := by
    intro a ha haX
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haX
    have H := (Finset.mem_filter.mp ha).2
    rw [← hja,hPX j hj] at H
    exact ⟨Finset.subset_union_left.trans H,Finset.mem_image.mpr
      ⟨j,Finset.mem_inter.mpr ⟨hj,H (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩,hja⟩⟩
  have hY' : ∀ a ∈ F, a ∈ Y → Q ⊆ E ∧ a ∈ Y' := by
    intro a ha haY
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp haY
    have H := (Finset.mem_filter.mp ha).2
    rw [← hja,hQY j hj] at H
    exact ⟨Finset.subset_union_left.trans H,Finset.mem_image.mpr
      ⟨j,Finset.mem_inter.mpr ⟨hj,H (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩,hja⟩⟩
  have hF : F.card > E.card := hEc ▸ hE
  by_cases hpE : P ⊆ E
  · by_cases hqE : Q ⊆ E
    · have hsub : F ⊆ R' ∪ X' ∪ Y' := by
        intro a ha
        rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with hax|hay
        · rcases Finset.mem_union.mp hax with har|hax
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hR' a ha har))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hX' a ha hax).2)
        · exact Finset.mem_union_right _ (hY' a ha hay).2
      have hRPQ : Disjoint R' (P ∪ Q) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).1).2 (Finset.mem_union_left _ hb)
      have hJPQ : Disjoint J (P ∪ Q) :=
        Disjoint.mono_left Finset.inter_subset_left hPQT.symm
      have H := Finset.card_le_card (Finset.union_subset (Finset.union_subset hR'E hJE)
        (Finset.union_subset hpE hqE))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRPQ,hJPQ⟩),
        Finset.card_union_of_disjoint hRJ,Finset.card_union_of_disjoint hPQ,hPc,hQc] at H
      have K := Finset.card_le_card hsub
      have K1 := Finset.card_union_le R' X'
      have K2 := Finset.card_union_le (R' ∪ X') Y'
      rw [hX'c] at K1
      rw [hY'c] at K2
      omega
    · have hsub : F ⊆ R' ∪ X' := by
        intro a ha
        rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with hax|hay
        · rcases Finset.mem_union.mp hax with har|hax
          · exact Finset.mem_union_left _ (hR' a ha har)
          · exact Finset.mem_union_right _ (hX' a ha hax).2
        · exact False.elim (hqE (hY' a ha hay).1)
      have K := Finset.card_le_card hsub
      have K1 := Finset.card_union_le R' X'
      rw [hX'c] at K1
      omega
  · have hsub : F ⊆ R' ∪ Y' := by
      intro a ha
      rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with hax|hay
      · rcases Finset.mem_union.mp hax with har|hax
        · exact Finset.mem_union_left _ (hR' a ha har)
        · exact False.elim (hpE (hX' a ha hax).1)
      · exact Finset.mem_union_right _ (hY' a ha hay).2
    have K := Finset.card_le_card hsub
    have K1 := Finset.card_union_le R' Y'
    rw [hY'c] at K1
    omega

end Erdos983Intermediate

namespace Erdos983Intermediate.Param
open Filter Real
open scoped Topology

noncomputable def lowerS (e : ℝ) (S : ℝ) : ℕ := ⌊(1-e)*S/log S⌋₊
noncomputable def lowerP (S : ℝ) : ℕ := ⌈10*S⌉₊
noncomputable def lowerM (e : ℝ) (n : ℕ) (S : ℝ) : ℕ := ⌊(n:ℝ)*exp (-(1-e/2)*S)⌋₊

private theorem shape_atTop {S : ℕ→ℝ}
    (hshape : Tendsto (fun n => S n/L n) atTop atTop) : Tendsto S atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro A
  filter_upwards [L_tendsto.eventually_ge_atTop 1,
    hshape.eventually_ge_atTop (max A 0)] with n hL hS
  have h := (le_div_iff₀ (show 0<L n by linarith)).mp hS
  have h' := mul_le_mul_of_nonneg_left hL (le_max_right A 0)
  linarith [le_max_left A (0:ℝ)]

set_option maxHeartbeats 400000 in
/-- Availability of two growing disjoint small cofactor prime supports and
many further primes under the sublogarithmic window. -/
theorem double_lower_availability (S : ℕ→ℝ) (t : ℕ→ℕ) (e : ℝ)
    (he : 0<e) (he' : e<1/4)
    (hshape : Tendsto (fun n => S n/L n) atTop atTop)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0))
    (ht : ∀ᶠ n in atTop, (t n:ℝ)=(n:ℝ)*exp (-S n)) :
    ∀ᶠ n in atTop,
      let s := lowerS e (S n)
      let P := lowerP (S n)
      let M := lowerM e n (S n)
      0<s ∧ 0<t n ∧ P≤n ∧ M≤n ∧ 2*s≤P.primeCounting ∧ P^s*M≤n ∧ t n+4*s≤M.primeCounting := by
  let a := 1-e/2
  have ha : 0<a := by dsimp [a]; linarith
  have ha1 : a≤1 := by dsimp [a]; linarith
  have hSt := shape_atTop hshape
  have hlogS := Real.tendsto_log_atTop.comp hSt
  have hlogn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPtop : Tendsto (fun n => lowerP (S n)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro N
    filter_upwards [hSt.eventually_ge_atTop (N:ℝ)] with n hN
    have H : (N:ℝ)≤(lowerP (S n):ℝ) := (show (N:ℝ)≤10*S n by linarith [show (0:ℝ)≤N by positivity]).trans (Nat.le_ceil _)
    exact_mod_cast H
  have hSsixteenth : ∀ᶠ n in atTop, S n ≤ log n/16 := by
    filter_upwards [hsmall.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
      hlogn.eventually_ge_atTop 1] with n hn hl
    change 1≤log (n:ℝ) at hl
    have H := (div_lt_iff₀ (show 0<log (n:ℝ) by linarith)).mp hn
    linarith
  have hraw : Tendsto (fun n : ℕ => (n:ℝ)*exp (-a*S n)) atTop atTop := by
    have H := (Real.tendsto_exp_atTop.comp (hlogn.const_mul_atTop (show (0:ℝ)<1/2 by norm_num)))
    refine tendsto_atTop_mono' atTop ?_ H
    filter_upwards [hSsixteenth,hSt.eventually_ge_atTop 0,hlogn.eventually_ge_atTop 4,
      eventually_gt_atTop (0:ℕ)] with n hs hs0 hl hn
    change 4≤log (n:ℝ) at hl
    have hlog0 : 0≤log (n:ℝ) := by linarith
    have heq : exp (log (n:ℝ)-a*S n)=(n:ℝ)*exp (-a*S n) := by
      rw [Real.exp_sub,Real.exp_log (by positivity : 0<(n:ℝ)),show -a*S n=-(a*S n) by ring,Real.exp_neg]
      ring
    rw [← heq]
    apply Real.exp_le_exp.mpr
    change (1/2:ℝ)*log n ≤ log n-a*S n
    have hh := mul_le_mul_of_nonneg_right ha1 hs0
    linarith
  have hMtop : Tendsto (fun n => lowerM e n (S n)) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro N
    filter_upwards [hraw.eventually_ge_atTop (N:ℝ)] with n hn
    exact Nat.le_floor hn
  have hsqrtS := Real.tendsto_sqrt_atTop.comp hSt
  filter_upwards [hPtop.eventually pnt_tenth_bounds,hMtop.eventually pnt_tenth_bounds,
    hMtop.eventually_ge_atTop 2,hSsixteenth,ht,hSt.eventually_ge_atTop 11,
    hlogS.eventually_ge_atTop (2*log 11/e),hlogS.eventually_ge_atTop 1,
    hraw.eventually_ge_atTop 2,hshape.eventually_ge_atTop (4/e),
    L_tendsto.eventually_ge_atTop 10,hlogn.eventually_ge_atTop 4,
    hsqrtS.eventually_ge_atTop 8,
    eventually_gt_atTop (1:ℕ)] with n hPnt hMnt hM2 hSsq ht hS11 hlogbig hlog1
      hraw2 hshape hL hlog4 hsS8 hn1
  change 1≤log (S n) at hlog1
  change 2*log (11:ℝ)/e≤log (S n) at hlogbig
  change 4≤log (n:ℝ) at hlog4
  change 8≤sqrt (S n) at hsS8
  let x := S n
  let s := lowerS e x
  let P := lowerP x
  let M := lowerM e n x
  let m := (n:ℝ)*exp (-a*x)
  have hx : 0<x := by dsimp [x]; linarith
  have hlogx : 0<log x := by dsimp [x]; linarith
  have hnR : (1:ℝ)<n := by exact_mod_cast hn1
  have hn0 : 0<(n:ℝ) := by linarith
  have hl : 0<log (n:ℝ) := by linarith
  have hPlo : 10*x ≤ (P:ℝ) := Nat.le_ceil _
  have hPhi : (P:ℝ)≤11*x := by
    have H := Nat.ceil_lt_add_one (show 0≤10*x by positivity)
    change (P:ℝ)<10*x+1 at H
    linarith only [H,hS11]
  have hP0 : (0:ℝ)<P := by linarith
  have hsHi : (s:ℝ)≤(1-e)*x/log x := Nat.floor_le (div_nonneg (mul_nonneg (by linarith : 0≤1-e) hx.le) hlogx.le)
  have hxsq : log x ≤ 2*sqrt x := by
    have H := Real.log_le_rpow_div hx.le (show 0<(1/2:ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at H
    linarith
  have hs1 : 1≤s := by
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ hlogx,one_mul]
    have H : 8≤sqrt x := hsS8
    have H1 : 8*sqrt x≤x := by nlinarith only [H,Real.sq_sqrt hx.le,Real.sqrt_nonneg x,mul_nonneg (Real.sqrt_nonneg x) (show 0≤sqrt x-8 by linarith)]
    have H2 : (3/4:ℝ)*x≤(1-e)*x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    linarith only [hxsq,H1,H2,Real.sqrt_nonneg x]
  have hSle : (s:ℝ)≤x := by
    apply hsHi.trans
    rw [div_le_iff₀ hlogx]
    have H : 1≤log x := hlog1
    have H' := mul_le_mul_of_nonneg_right (show 1-e≤log x by linarith) hx.le
    simpa [mul_comm] using H'
  have hlogP : log (P:ℝ)≤log x+log 11 := by
    calc
      _ ≤ log (11*x) := Real.log_le_log hP0 hPhi
      _ = log x+log 11 := by rw [Real.log_mul (by norm_num) hx.ne']; ring
  have hlogP2 : log (P:ℝ)≤2*log x := by
    have H : log 11≤log x := Real.log_le_log (by norm_num) hS11
    linarith
  have hpc : 2*s≤P.primeCounting := by
    have H : (2*(s:ℝ))*log x ≤ (2:ℝ)*x := by
      have H' := (le_div_iff₀ hlogx).mp hsHi
      nlinarith only [H',mul_nonneg he.le hx.le]
    have J : (2*(s:ℝ)) * log (P:ℝ) ≤ (9/10:ℝ)*P := by
      have H' := mul_le_mul_of_nonneg_left hlogP2 (show 0≤2*(s:ℝ) by positivity)
      linarith only [H,H',hPlo,hx]
    have Hp := hPnt.1
    change (9/10:ℝ)*P ≤ (P.primeCounting:ℝ)*log P at Hp
    have hlogP0 : 0<log (P:ℝ) := Real.log_pos (by linarith)
    exact_mod_cast le_of_mul_le_mul_right (J.trans Hp) hlogP0
  have hpow : (P:ℝ)^s ≤ exp (a*x) := by
    rw [show (P:ℝ)^s = exp ((s:ℝ)*log P) by rw [Real.exp_nat_mul,Real.exp_log hP0]]
    apply Real.exp_le_exp.mpr
    have H : log 11≤(e/2)*log x := by
      have H' := (div_le_iff₀ he).mp hlogbig
      dsimp [x] at *
      linarith
    have H' : log (P:ℝ)≤(1+e/2)*log x := by linarith
    have H'' := mul_le_mul_of_nonneg_left H' (show (0:ℝ)≤s by positivity)
    have H''' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogx).mp hsHi) (show (0:ℝ)≤1+e/2 by positivity)
    have Ha : (1+e/2)*(1-e)≤a := by dsimp [a]; nlinarith only [sq_nonneg e]
    have H4 := mul_le_mul_of_nonneg_right Ha hx.le
    nlinarith only [H'',H''',H4]
  have hm0 : 0≤m := by positivity
  have hMhi : (M:ℝ)≤m := Nat.floor_le hm0
  have hMlo : m/2≤(M:ℝ) := by
    have H := Nat.lt_floor_add_one m
    have H' : 2≤m := hraw2
    change m < (M:ℝ)+1 at H
    linarith
  have hMn : (M:ℝ)≤n := by
    apply hMhi.trans
    have H : exp (-a*x)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha.le hx.le])
    simpa [m] using mul_le_mul_of_nonneg_left H hn0.le
  have hprod : P^s*M≤n := by
    have H : (P:ℝ)^s*(M:ℝ)≤n := by
      calc
        _ ≤ exp (a*x)*m := mul_le_mul hpow hMhi (by positivity) (by positivity)
        _ = n := by dsimp [m]; rw [show -a*x=-(a*x) by ring,Real.exp_neg]; field_simp
    exact_mod_cast H
  have hlogN : log (n:ℝ)≤2*sqrt (n:ℝ) := by
    have H := Real.log_le_rpow_div hn0.le (show 0<(1/2:ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at H
    linarith
  have hPn : P≤n := by
    have H : (P:ℝ)≤n := by
      have H' := Real.log_le_sub_one_of_pos hn0
      linarith only [hPhi,hSsq,H',hl,hn0]
    exact_mod_cast H
  have htEq : (t n:ℝ)=(n:ℝ)*exp (-x) := ht
  have ht0 : (0:ℝ)<t n := by rw [htEq]; positivity
  have htlarge : sqrt (n:ℝ)≤t n := by
    rw [htEq,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0]
    have heq : exp (log (n:ℝ)-x)=(n:ℝ)*exp (-x) := by
      rw [Real.exp_sub,Real.exp_log hn0,Real.exp_neg]; ring
    rw [← heq]
    apply Real.exp_le_exp.mpr
    linarith [hSsq]
  have h4s : 4*(s:ℝ)≤t n := by
    have H : 4*(s:ℝ)≤sqrt (n:ℝ) := by linarith only [hSsq,hSle,hlogN,Real.sqrt_nonneg (n:ℝ)]
    exact H.trans htlarge
  change 2≤M at hM2
  have hMlog : log (M:ℝ)≤log n := Real.log_le_log (by exact_mod_cast (show 0<M by omega)) hMn
  have hcount : (2:ℝ)*t n ≤ M.primeCounting := by
    have H : (2:ℝ)*t n*log n ≤ (9/10:ℝ)*M := by
      have hshape' : 4/e ≤ x/L n := hshape
      have Hs := (le_div_iff₀ (show 0<L n by linarith)).mp hshape'
      have Hs' : 2*L n≤e*x/2 := by
        have H := mul_le_mul_of_nonneg_left Hs he.le
        have H1 : e*(4/e)=4 := by field_simp
        have H2 : e*(4/e*L n)=4*L n := by rw [← mul_assoc,H1]
        rw [H2] at H
        linarith only [H]
      have hLexp : exp (L n)=log (n:ℝ) := Real.exp_log hl
      have hle : (log (n:ℝ))^2≤exp (e*x/2) := by
        rw [← hLexp,← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by push_cast; linarith)
      have hloglarge : (5:ℝ)≤log n := by
        rw [← hLexp]; linarith [Real.add_one_le_exp (L n)]
      have hbig : 2*log (n:ℝ)≤(9/20:ℝ)*exp (e*x/2) := by
        nlinarith only [mul_nonneg (show 0≤log (n:ℝ)-5 by linarith) hl.le,hle,hl]
      have H1 : 2*(t n:ℝ)*log n ≤ (9/20:ℝ)*m := by
        rw [htEq]
        dsimp [m,a]
        have E : exp (-x)*exp (e*x/2)=exp (-(1-e/2)*x) := by rw [← Real.exp_add]; congr 1; ring
        rw [← E]
        nlinarith only [mul_le_mul_of_nonneg_left hbig (mul_nonneg hn0.le (exp_pos (-x)).le)]
      linarith
    have H' : (2:ℝ)*t n*log (M:ℝ) ≤ (M.primeCounting:ℝ)*log (M:ℝ) := by
      apply (mul_le_mul_of_nonneg_left hMlog (by positivity : 0≤2*(t n:ℝ))).trans
      exact H.trans hMnt.1
    exact le_of_mul_le_mul_right H' (Real.log_pos (by exact_mod_cast (show 1<M by omega)))
  change 0<s ∧ 0<t n ∧ P≤n ∧ M≤n ∧ 2*s≤P.primeCounting ∧ P^s*M≤n ∧ t n+4*s≤M.primeCounting
  refine ⟨by omega,by exact_mod_cast ht0,hPn,by exact_mod_cast hMn,hpc,hprod,?_⟩
  have H : (t n:ℝ)+4*(s:ℝ)≤M.primeCounting := by linarith
  exact_mod_cast H
end Erdos983Intermediate.Param

namespace Erdos983Intermediate
open Finset Filter Real Param
open scoped Topology BigOperators

/-- The finite availability inequalities suffice to choose the three prime sets. -/
theorem double_cofactor_from_cutoffs {n s t P M : ℕ}
    (hs : 0<s) (ht : 0<t) (hP : P≤n) (hM : M≤n)
    (hPc : 2*s≤P.primeCounting) (hprod : P^s*M≤n)
    (hMc : t+4*s≤M.primeCounting) : 4*s < f (n.primeCounting+t) n := by
  obtain ⟨U,hUP,hUc⟩ := Finset.exists_subset_card_eq
    (show 2*s≤P.primesLE.card by rwa [Nat.primesLE_card_eq_primeCounting])
  obtain ⟨X,hXU,hXs⟩ := Finset.exists_subset_card_eq (show s≤U.card by omega)
  let Y := U \ X
  have hYU : Y⊆U := Finset.sdiff_subset
  have hYs : Y.card=s := by
    rw [show Y=U\X from rfl,Finset.card_sdiff_of_subset hXU,hUc,hXs]
    omega
  have hXY : Disjoint X Y := by
    exact Finset.disjoint_sdiff
  have hTc : t+2*s≤(M.primesLE\U).card := by
    have H := Finset.card_sdiff_add_card_inter M.primesLE U
    have J := Finset.card_le_card (Finset.inter_subset_right : M.primesLE ∩ U ⊆ U)
    rw [Nat.primesLE_card_eq_primeCounting] at H
    omega
  obtain ⟨T,hTM,hTs⟩ := Finset.exists_subset_card_eq hTc
  have hTU : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro p hp hpt
    exact (Finset.mem_sdiff.mp (hTM hpt)).2 hp
  have hXm : X⊆n.primesLE := hXU.trans (hUP.trans (Nat.primesLE_mono hP))
  have hYm : Y⊆n.primesLE := hYU.trans (hUP.trans (Nat.primesLE_mono hP))
  have hTm : T⊆n.primesLE := hTM.trans (Finset.sdiff_subset.trans (Nat.primesLE_mono hM))
  have hprodX : ∏ p ∈ X, p ≤ P^s := by
    calc
      _ ≤ ∏ _p ∈ X, P := Finset.prod_le_prod (fun p hp => (Nat.mem_primesLE.mp (hUP (hXU hp))).1)
      _ = _ := by simp [hXs]
  have hprodY : ∏ p ∈ Y, p ≤ P^s := by
    calc
      _ ≤ ∏ _p ∈ Y, P := Finset.prod_le_prod (fun p hp => (Nat.mem_primesLE.mp (hUP (hYU hp))).1)
      _ = _ := by simp [hYs]
  exact double_cofactor_lower X Y T hs ht hXm hYm hTm hXY
    (Disjoint.mono_left hXU hTU) (Disjoint.mono_left hYU hTU) hXs hYs hTs
    (fun q hq => (Nat.mul_le_mul hprodX (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hTM hq)).1).1).trans hprod)
    (fun q hq => (Nat.mul_le_mul hprodY (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (hTM hq)).1).1).trans hprod)

/-- The varying prime-cofactor parameters yield the exact finite lower bound
for the original universal prime-support function. -/
theorem eventual_double_cofactor_lower (S : ℕ→ℝ) (k : ℕ→ℕ) (e : ℝ)
    (he : 0<e) (he' : e<1/4)
    (hshape : Tendsto (fun n => S n/L n) atTop atTop)
    (hsmall : Tendsto (fun n => S n/log n) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, n.primeCounting < k n)
    (htEq : ∀ᶠ n in atTop, ((k n-n.primeCounting:ℕ):ℝ)=(n:ℝ)*exp (-S n)) :
    ∀ᶠ n in atTop, 4*lowerS e (S n)<f (k n) n := by
  have H := double_lower_availability S (fun n => k n-n.primeCounting) e he he' hshape hsmall htEq
  filter_upwards [H,hk] with n hn hkn
  obtain ⟨hs,ht,hP,hM,hPc,hprod,hMc⟩ := hn
  have H' := double_cofactor_from_cutoffs hs ht hP hM hPc hprod hMc
  have heq : n.primeCounting+(k n-n.primeCounting)=k n := by omega
  rwa [heq] at H'

/-- Floors are negligible on the scale S/log S. -/
theorem lowerS_normalized (S : ℕ→ℝ) (e : ℝ) (he : 0<e) (he' : e<1/4)
    (hS : Tendsto S atTop atTop) :
    Tendsto (fun n => (lowerS e (S n):ℝ)/(S n/log (S n))) atTop (𝓝 (1-e)) := by
  have hlogratio : Tendsto (fun n => log (S n)/S n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hS
  have hlow : Tendsto (fun n => (1-e)-log (S n)/S n) atTop (𝓝 (1-e)) := by
    simpa using (tendsto_const_nhds (x := 1-e)).sub hlogratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hS.eventually_gt_atTop 1] with n hn
    have hpos : 0<S n/log (S n) := div_pos (by linarith) (Real.log_pos hn)
    have hf := Nat.lt_floor_add_one ((1-e)*S n/log (S n))
    change (1-e)*S n/log (S n)<(lowerS e (S n):ℝ)+1 at hf
    have hEq : log (S n)/S n = 1/(S n/log (S n)) := by field_simp
    have H : (1-e)*(S n/log (S n))-1≤(lowerS e (S n):ℝ) := by rw [← mul_div_assoc]; linarith
    calc
      _ = ((1-e)*(S n/log (S n))-1)/(S n/log (S n)) := by rw [sub_div,mul_div_cancel_right₀ _ hpos.ne',← hEq]
      _ ≤ _ := div_le_div_of_nonneg_right H hpos.le
  · filter_upwards [hS.eventually_gt_atTop 1] with n hn
    have hpos : 0<S n/log (S n) := div_pos (by linarith) (Real.log_pos hn)
    rw [div_le_iff₀ hpos,← mul_div_assoc]
    exact Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.log_pos hn).le)

end Erdos983Intermediate
