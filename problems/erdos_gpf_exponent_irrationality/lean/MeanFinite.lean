module

public import problems.erdos_gpf_exponent_irrationality.lean.RoughBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset

def inputSet (X : ℕ) : Finset ℕ := (Ico 1 (X+1)).filter (fun n => shifted n≤X)

def inputAP (M r X : ℕ) : Finset ℕ := (inputSet X).filter (fun n => shifted n % M=r)

def goodInputs (X L : ℕ) (R : ℕ → Prop) [DecidablePred R] : Finset ℕ :=
  (inputSet X).filter (fun n => L<n.maxPrimeFac ∧ R (shifted n))

def cofactorBound (X p : ℕ) : ℕ := X/p-1

theorem coeffSumAP_eq_inputAP (M r X : ℕ) : coeffSumAP M r X=(inputAP M r X).card := by
  unfold coeffSumAP
  rw [sum_coeff_fiber _ X (by intro k hk; exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1))]
  apply card_bij (fun n _ => n+1)
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
    obtain ⟨hbound,hmod⟩ := mem_filter.mp hn2
    simp only [inputAP,inputSet,mem_filter,mem_Ico]
    exact ⟨⟨⟨by omega,by have := mem_range.mp hn1; omega⟩,by have := mem_range.mp hbound; exact Nat.le_of_lt_succ this⟩,hmod⟩
  · intro n hn m hm h; omega
  · intro b hb
    simp only [inputAP,inputSet,mem_filter,mem_Ico] at hb
    refine ⟨b-1,?_,by omega⟩
    simp only [mem_filter,mem_range]
    have he : expn (b-1)=shifted b := by unfold expn; rw [show b-1+1=b by omega]
    rw [he]
    exact ⟨by omega,⟨by omega,hb.2⟩⟩

theorem shifted_mul_prime {p a : ℕ} (hp : p.Prime) (ha : 0<a) (hpa : a.maxPrimeFac≤p) :
    (p*a).maxPrimeFac=p ∧ shifted (p*a)=p*(a+1) := by
  have hP : (p*a).maxPrimeFac=p := by
    rw [Nat.maxPrimeFac_mul hp.ne_zero ha.ne', hp.maxPrimeFac_eq_self, max_eq_left hpa]
  exact ⟨hP,by rw [shifted,hP,Nat.mul_add,Nat.mul_one]⟩

theorem good_inputs_decomp {X L : ℕ} (hL : 1≤L) (R : ℕ→Prop) [DecidablePred R] :
    (goodInputs X L R).card =
      ∑ p∈highPrimes X L, ((smoothSet (cofactorBound X p) p).filter (fun a => R (p*(a+1)))).card := by
  rw [←card_sigma]
  symm
  apply card_bij (fun pa _ => pa.1*pa.2)
  · intro pa hpa
    obtain ⟨hpm,ham⟩ := mem_sigma.mp hpa
    obtain ⟨hlp,hpX,hp⟩ := mem_highPrimes.mp hpm
    obtain ⟨ha',hR⟩ := mem_filter.mp ham
    obtain ⟨ha,haX,hPa⟩ := mem_smoothSet.mp ha'
    have hpos : 0<pa.1*pa.2 := Nat.mul_pos hp.pos (by omega)
    have h1 := shifted_mul_prime hp (by omega : 0<pa.2) hPa
    have hYX : pa.2+1≤X/pa.1 := by
      unfold cofactorBound at haX
      omega
    have hF : shifted (pa.1*pa.2)≤X := by
      rw [h1.2,mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hYX
    have hnX := (shifted_ge (pa.1*pa.2)).trans hF
    simp only [goodInputs,inputSet,mem_filter,mem_Ico]
    exact ⟨⟨⟨by omega,by omega⟩,hF⟩,by simpa [h1.1,h1.2] using And.intro hlp hR⟩
  · intro pa hpa qa hqa he
    obtain ⟨hpma,hama⟩ := mem_sigma.mp hpa
    obtain ⟨hqma,hbma⟩ := mem_sigma.mp hqa
    have hp := (mem_highPrimes.mp hpma).2.2
    have hq := (mem_highPrimes.mp hqma).2.2
    have ha := mem_smoothSet.mp (mem_filter.mp hama).1
    have hb := mem_smoothSet.mp (mem_filter.mp hbma).1
    have hP : (pa.1*pa.2).maxPrimeFac=pa.1 := (shifted_mul_prime hp (by omega) ha.2.2).1
    have hQ : (qa.1*qa.2).maxPrimeFac=qa.1 := (shifted_mul_prime hq (by omega) hb.2.2).1
    have hf : pa.1=qa.1 := hP.symm.trans (he ▸ hQ)
    apply Sigma.ext hf
    have hh : pa.2=qa.2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hf] at he ⊢; exact he)
    exact heq_of_eq hh
  · intro n hn
    simp only [goodInputs,inputSet,mem_filter,mem_Ico] at hn
    let p:=n.maxPrimeFac
    have hp' : L<p := hn.2.1
    have hn' : 1<n := Nat.one_lt_maxPrimeFac_iff.mp (by omega : 1<n.maxPrimeFac)
    have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn'
    obtain ⟨a,ha⟩ := (Nat.maxPrimeFac_dvd (n:=n))
    have ha1 : 0<a := by
      by_contra h
      have h' : a=0 := by omega
      rw [h',Nat.mul_zero] at ha
      omega
    have hmax : a.maxPrimeFac≤p := by
      have hh := Nat.maxPrimeFac_mul hp.ne_zero ha1.ne'
      change n=p*a at ha
      rw [←ha] at hh
      rw [hp.maxPrimeFac_eq_self] at hh
      change p = max p a.maxPrimeFac at hh
      omega
    have h1 := shifted_mul_prime hp ha1 hmax
    have hF : p*(a+1)≤X := by rw [←h1.2,←ha]; exact hn.1.2
    have haX : a≤cofactorBound X p := by
      have h2 := (Nat.le_div_iff_mul_le hp.pos).mpr (show (a+1)*p≤X by rwa [mul_comm])
      unfold cofactorBound
      omega
    have hnX : n≤X := by omega
    have hpX : p≤X := Nat.maxPrimeFac_le.trans hnX
    refine ⟨⟨p,a⟩,mem_sigma.mpr ⟨mem_highPrimes.mpr ⟨hp',hpX,hp⟩,mem_filter.mpr ⟨mem_smoothSet.mpr ⟨Nat.one_le_of_lt ha1,haX,hmax⟩,?_⟩⟩,ha.symm⟩
    rw [←h1.2,←ha]
    exact hn.2.2

theorem good_total_eq {X L : ℕ} (hL : 1≤L) :
    (goodInputs X L (fun _=>True)).card = ∑ p∈highPrimes X L,(smoothSet (cofactorBound X p) p).card := by
  rw [good_inputs_decomp hL]
  simp

theorem good_ap_error {X L M r : ℕ} (hM : 0<M) (hr : r<M) (hLM : M≤L) :
    |((goodInputs X L (fun k => k%M=r)).card:ℝ) - ((goodInputs X L (fun _=>True)).card:ℝ)/M|
      ≤ ∑ p∈highPrimes X L, 2*((roughSets (cofactorBound X p) p).card:ℝ) := by
  have hL : 1≤L := by omega
  rw [good_inputs_decomp hL,good_total_eq hL,Nat.cast_sum,Nat.cast_sum,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  have hp' := mem_highPrimes.mp hp
  have hc : M.Coprime p := high_prime_coprime hM hLM hp
  obtain ⟨b,hb,hres⟩ := affine_residue hM hc hr 1
  have he : (smoothSet (cofactorBound X p) p).filter (fun a => p*(a+1)%M=r) =
      (apSet M b (cofactorBound X p)).filter (fun a => a.maxPrimeFac≤p) := by
    ext a
    simp only [mem_filter,mem_smoothSet,mem_apSet,hres]
    tauto
  rw [he]
  exact smooth_ap_error hM hb (by omega) _

theorem input_ap_error {X L M r : ℕ} (hM : 0<M) (hr : r<M) (hLM : M≤L) :
    |((inputAP M r X).card:ℝ) - ((inputSet X).card:ℝ)/M| ≤
      2*((smoothSet X L).card:ℝ) + 2*∑ p∈highPrimes X L, ((roughSets (cofactorBound X p) p).card:ℝ) := by
  let A:=goodInputs X L (fun k => k%M=r)
  let B:=goodInputs X L (fun _=>True)
  let C:=(inputAP M r X).filter (fun n => ¬L<n.maxPrimeFac)
  let D:=(inputSet X).filter (fun n => ¬L<n.maxPrimeFac)
  have he1 : A.card+C.card=(inputAP M r X).card := by
    have he : A=(inputAP M r X).filter (fun n=>L<n.maxPrimeFac) := by
      ext n; simp [A,goodInputs,inputAP,and_left_comm,and_comm,and_assoc]
    rw [he]
    apply card_filter_add_card_filter_not
  have he2 : B.card+D.card=(inputSet X).card := by
    have he : B=(inputSet X).filter (fun n=>L<n.maxPrimeFac) := by simp [B,goodInputs]
    rw [he]
    apply card_filter_add_card_filter_not
  have hC : C.card≤(smoothSet X L).card := by
    apply card_le_card
    intro n hn
    simp only [C,inputAP,inputSet,mem_filter,mem_Ico] at hn
    exact mem_smoothSet.mpr ⟨hn.1.1.1.1,by omega,by omega⟩
  have hD : D.card≤(smoothSet X L).card := by
    apply card_le_card
    intro n hn
    simp only [D,inputSet,mem_filter,mem_Ico] at hn
    exact mem_smoothSet.mpr ⟨hn.1.1.1,by omega,by omega⟩
  have hC' : (C.card:ℝ)≤(smoothSet X L).card := by exact_mod_cast hC
  have hD' : (D.card:ℝ)/M≤(smoothSet X L).card := by
    refine (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1≤M by omega))).trans ?_
    exact_mod_cast hD
  have he1' : (A.card:ℝ)+(C.card:ℝ)=(inputAP M r X).card := by exact_mod_cast he1
  have he2' : (B.card:ℝ)+(D.card:ℝ)=(inputSet X).card := by exact_mod_cast he2
  have hgood := good_ap_error (X:=X) (L:=L) hM hr hLM
  change |(A.card:ℝ)-(B.card:ℝ)/M|≤_ at hgood
  rw [←mul_sum] at hgood
  have he : ((inputAP M r X).card:ℝ)-((inputSet X).card:ℝ)/M =
      ((A.card:ℝ)-(B.card:ℝ)/M)+((C.card:ℝ)-(D.card:ℝ)/M) := by
    rw [←he1',←he2',add_div]; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  have hsmall : |(C.card:ℝ)-(D.card:ℝ)/M| ≤ 2*((smoothSet X L).card:ℝ) := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity : 0≤(D.card:ℝ)/M)]
    linarith
  linarith

end ErdosGPF
