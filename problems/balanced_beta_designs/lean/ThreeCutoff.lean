module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Sqrt
public import problems.balanced_beta_designs.lean.LcmBound

@[expose] public section
namespace BalancedBetaThree
open Finset

/-- The arithmetic input to the cutoff. The factor B may have multiplicities. -/
structure GapData (k B M : ℕ) (s : ℕ → ℕ) : Prop where
  k_ge : 144 ≤ k
  B_gt : 1 < B
  B_lt : B < k
  B_lower : k ≤ B+3*k.sqrt
  M_upper : M ≤ k+3*k.sqrt
  noThree : ¬3 ∣ B
  low : ∀ p, p=2 ∨ p∈B.primeFactors → k < p^s p
  high : ∀ p, p=2 ∨ p∈B.primeFactors → p^s p ≤ M

theorem sqrt_margin {k b : ℕ} (hk : 144≤k) (hz : b*(b+1)<5*k) :
    b+1 ≤ 3*k.sqrt := by
  have hR : 12≤k.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hks : k<(k.sqrt+1)^2 := Nat.lt_succ_sqrt' k
  by_contra! h
  have H := Nat.mul_le_mul (show 3*k.sqrt≤b by omega) (show 3*k.sqrt+1≤b+1 by omega)
  nlinarith

theorem R_ge {k B M s} (h : GapData k B M s) : 12≤k.sqrt :=
  Nat.le_sqrt'.mpr (by norm_num; exact h.k_ge)

theorem s_pos {k B M s} (h : GapData k B M s) {p : ℕ}
    (hp : p=2 ∨ p∈B.primeFactors) : 0<s p := by
  by_contra! hneg
  have hs : s p=0 := by omega
  have H := h.low p hp
  rw [hs,pow_zero] at H
  have := h.k_ge
  omega

theorem M_lt_two_k {k B M s} (h : GapData k B M s) : M<2*k := by
  have hR := R_ge h
  have hs := Nat.sqrt_le' k
  have hu := h.M_upper
  nlinarith

theorem M_lt_double_two {k B M s} (h : GapData k B M s) : M<2^(s 2+1) := by
  have H := h.low 2 (Or.inl rfl)
  rw [pow_succ]
  have := M_lt_two_k h
  omega

theorem product_pos {k B M s} (h : GapData k B M s) : 0<∏ p ∈ B.primeFactors,s p :=
  Finset.prod_pos fun _p hp => s_pos h (Or.inr hp)

/-- Weighted product argument, valid even when B is not squarefree. -/
theorem power_product_bound {k B M s} (h : GapData k B M s) :
    B^(∏ p ∈ B.primeFactors,s p) ≤ M^((∏ p ∈ B.primeFactors,s p)-1) := by
  let P := B.primeFactors
  let Q := ∏ p ∈ P,s p
  let e (p : ℕ) := B.factorization p*(Q/s p)
  let N := ∑ p ∈ P,e p
  change B^Q ≤ M^(Q-1)
  have hQ : 0<Q := product_pos h
  have hB := h.B_gt
  have hM : 0<M := (Nat.pow_pos (by decide : 0<2)).trans_le (h.high 2 (Or.inl rfl))
  have hcancel (p : ℕ) (hp : p∈P) : s p * (Q/s p)=Q := by
    rw [mul_comm,Nat.div_mul_cancel (Finset.dvd_prod_of_mem s hp)]
  have hquot (p : ℕ) (hp : p∈P) : 0<Q/s p := by
    apply Nat.pos_of_ne_zero
    intro hz
    have H := hcancel p hp
    rw [hz,mul_zero] at H
    exact hQ.ne' H.symm
  have hpos (p : ℕ) (hp : p∈P) : 0<e p := by
    obtain ⟨hprime,hdvd,hne⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mul_pos (hprime.factorization_pos_of_dvd hne hdvd) (hquot p hp)
  have HP : B = ∏ p ∈ P,p^B.factorization p := Nat.prod_primeFactors_pow_factorization (by omega)
  have hpow : (∏ p ∈ P,(p^s p)^e p)=B^Q := by
    rw [HP,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    rw [←pow_mul,←pow_mul]
    congr 1
    dsimp [e]
    rw [mul_left_comm,hcancel p hp,mul_comm]
  have hNlt : B^N < B^Q := by
    rw [←Finset.prod_pow_eq_pow_sum,←hpow]
    apply Finset.prod_lt_prod_of_nonempty₀
    · intro p hp
      exact Nat.pow_pos (by omega)
    · intro p hp
      exact Nat.pow_lt_pow_left (h.B_lt.trans (h.low p (Or.inr hp))) (hpos p hp).ne'
    · exact Nat.nonempty_primeFactors.mpr hB
  have hNQ : N<Q := (Nat.pow_lt_pow_iff_right hB).mp hNlt
  calc
    B^Q = ∏ p ∈ P,(p^s p)^e p := hpow.symm
    _ ≤ ∏ p ∈ P,M^e p := Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (h.high p (Or.inr hp)) _
    _ = M^N := Finset.prod_pow_eq_pow_sum P _ _
    _ ≤ M^(Q-1) := Nat.pow_le_pow_right hM (by omega)

/-- The local interval makes the ratio close to one after taking sqrt(k) powers. -/
theorem close_pow {k B M s} (h : GapData k B M s) :
    M^k.sqrt < 2^13 * B^k.sqrt := by
  let R := k.sqrt
  have hR : 12≤R := R_ge h
  have hk : R^2≤k := Nat.sqrt_le' k
  have hB : 0<B := by have := h.B_gt; omega
  have hM : 0<M := by have H:=h.high 2 (Or.inl rfl); have H' := pow_pos (by decide : 0<2) (s 2); omega
  have hBR : (0:ℝ)<B := by exact_mod_cast hB
  have hRR : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hd : M≤B+6*R := by have hl:=h.B_lower; have hu:=h.M_upper; change k≤B+3*R at hl; change M≤k+3*R at hu; omega
  have hb : 3*R^2≤4*B := by
    have H:=h.B_lower
    change k≤B+3*R at H
    nlinarith
  have hdR : (M:ℝ)≤B+6*R := by exact_mod_cast hd
  have hbR : 3*(R:ℝ)^2≤4*B := by exact_mod_cast hb
  have hratio : (M:ℝ)/B≤1+8/(R:ℝ) := by
    rw [div_le_iff₀ hBR]
    field_simp [hRR.ne']
    nlinarith [mul_le_mul_of_nonneg_right hdR hRR.le]
  have hBern : 1+8/(R:ℝ)≤(1+(R:ℝ)⁻¹)^8 := by
    simpa [div_eq_mul_inv] using (one_add_mul_le_pow (a:=(R:ℝ)⁻¹) (by have H : 0≤(R:ℝ)⁻¹ := inv_nonneg.mpr hRR.le; linarith : -2≤(R:ℝ)⁻¹) 8)
  have hpow : ((M:ℝ)/B)^R < (2:ℝ)^13 := by
    calc
      _ ≤ ((1+(R:ℝ)⁻¹)^8)^R := pow_le_pow_left₀ (by positivity) (hratio.trans hBern) R
      _ = ((1+(R:ℝ)⁻¹)^R)^8 := by rw [←pow_mul,Nat.mul_comm 8 R,pow_mul]
      _ ≤ (3:ℝ)^8 := pow_le_pow_left₀ (by positivity)
        ((Real.one_add_inv_pow_le_exp (n:=R)).trans Real.exp_one_lt_three.le) 8
      _ < (2:ℝ)^13 := by norm_num
  rw [div_pow,div_lt_iff₀ (pow_pos hBR _)] at hpow
  exact_mod_cast hpow

theorem gap_Product {k B M s} (h : GapData k B M s) :
    k.sqrt*s 2 < 13*(∏ p ∈ B.primeFactors,s p) := by
  let R := k.sqrt
  let Q := ∏ p ∈ B.primeFactors,s p
  change R*s 2<13*Q
  have hQ : 0<Q := product_pos h
  have hp : B^Q ≤ M^(Q-1) := power_product_bound h
  have hp' : M*B^Q≤M^Q := calc
    _ ≤ M*M^(Q-1) := Nat.mul_le_mul_left _ hp
    _ = M^Q := by conv_rhs => rw [←Nat.sub_add_cancel (by omega : 1≤Q),pow_succ']; rfl
  have hp'' : M^R*(B^R)^Q≤(M^R)^Q := by
    have H := Nat.pow_le_pow_left hp' R
    rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm Q R,pow_mul,pow_mul] at H
    exact H
  have hclose : M^R < 2^13*B^R := close_pow h
  have hlt : M^R < (2^13)^Q := by
    have H : M^R*(B^R)^Q < (2^13)^Q*(B^R)^Q := by
      refine hp''.trans_lt ?_
      rw [←mul_pow]
      exact pow_lt_pow_left₀ hclose (by positivity) hQ.ne'
    exact Nat.lt_of_mul_lt_mul_right H
  have hlow : 2^(s 2*R)≤M^R := by rw [pow_mul]; exact Nat.pow_le_pow_left (h.high 2 (Or.inl rfl)) R
  have H : 2^(s 2*R)<2^(13*Q) := by rw [pow_mul 2 13 Q]; exact hlow.trans_lt hlt
  have HH := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp H
  simpa [Nat.mul_comm] using HH

/-- Common exponent d≥2 for odd bases gives a gap above 4R. -/
theorem odd_power_gap {R x y d : ℕ} (hd : 2≤d) (hxy : x+2≤y) (hl : R^2<x^d) :
    x^d+4*R<y^d := by
  obtain ⟨e,rfl⟩ : ∃ e,d=e+2 := ⟨d-2,by omega⟩
  have hx : 0<x := by
    by_contra! h
    have hz : x=0:=by omega
    rw [hz] at hl
    simp at hl
  have hpow : x^(e+2) ≤ (x^(e+1))^2 := by rw [←pow_mul]; exact Nat.pow_le_pow_right hx (by omega)
  have hr : R<x^(e+1) := by
    by_contra! hn
    exact (not_lt_of_ge (hpow.trans (Nat.pow_le_pow_left hn 2))) hl
  have hp : x^e*(x+2)^2≤y^e*y^2 := Nat.mul_le_mul
    (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hxy _)
  have he1 : x^e*(x+2)^2 = x^(e+2)+4*x^(e+1)+4*x^e := by rw [pow_add,pow_add]; ring
  rw [he1,←pow_add] at hp
  omega

theorem odd_coprime {k B M s} (h : GapData k B M s)
    {p q : ℕ} (hp : p∈B.primeFactors) (hq : q∈B.primeFactors) (hp2 : p≠2) (hq2 : q≠2)
    (hpq : p≠q) : Nat.Coprime (s p) (s q) := by
  let d := Nat.gcd (s p) (s q)
  have hpP := (Nat.mem_primeFactors.mp hp).1
  have hqP := (Nat.mem_primeFactors.mp hq).1
  have hsp := s_pos h (Or.inr hp)
  have hsq := s_pos h (Or.inr hq)
  have hdpos : 0<d := Nat.gcd_pos_of_pos_left _ hsp
  by_contra! hc
  have hd : 2≤d := by have hne : d≠1:=hc; omega
  obtain ⟨i,hi⟩ := Nat.gcd_dvd_left (s p) (s q)
  obtain ⟨j,hj⟩ := Nat.gcd_dvd_right (s p) (s q)
  change s p=d*i at hi
  change s q=d*j at hj
  have hp' : p^s p=(p^i)^d := by rw [hi,Nat.mul_comm d i,pow_mul]
  have hq' : q^s q=(q^j)^d := by rw [hj,Nat.mul_comm d j,pow_mul]
  have hn : p^s p≠q^s q := by
    intro he
    have H : p ∣ q^s q := he ▸ dvd_pow_self p hsp.ne'
    exact hpq ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp (hpP.dvd_of_dvd_pow H))
  have hbase : p^i≠q^j := fun he => hn (hp'.trans (he ▸ hq'.symm))
  have hop : Odd (p^i) := (hpP.odd_of_ne_two hp2).pow
  have hoq : Odd (q^j) := (hqP.odd_of_ne_two hq2).pow
  have hop' := Nat.odd_iff.mp hop
  have hoq' := Nat.odd_iff.mp hoq
  have hlp := h.low p (Or.inr hp)
  have hlq := h.low q (Or.inr hq)
  have hup := h.high p (Or.inr hp)
  have huq := h.high q (Or.inr hq)
  rw [hp'] at hlp hup
  rw [hq'] at hlq huq
  have hm := h.M_upper
  have hR := Nat.sqrt_le' k
  rcases lt_or_gt_of_ne hbase with hlt | hgt
  · have H := odd_power_gap hd (show p^i+2≤q^j by omega) (hR.trans_lt hlp)
    omega
  · have H := odd_power_gap hd (show q^j+2≤p^i by omega) (hR.trans_lt hlq)
    omega

private theorem small_prime_certificate : ∀ p : Fin 37, p.val.Prime → p.val≠2 → p.val≠3 →
    p.val∈({5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide

theorem odd_product_bound {k B M s} (h : GapData k B M s) :
    (∏ p ∈ B.primeFactors.erase 2,s p) ≤ (s 2+1)^9*4^((s 2+1)/5) := by
  let P := B.primeFactors.erase 2
  let L := P.filter (fun p=>p<37)
  let H := P.filter (fun p=>¬p<37)
  have hMem {p : ℕ} (hp : p∈P) : p∈B.primeFactors := (Finset.mem_erase.mp hp).2
  have hL : L⊆({5,7,11,13,17,19,23,29,31} : Finset ℕ) := by
    intro p hp
    obtain ⟨hp0,hlt⟩ := Finset.mem_filter.mp hp
    have hpP := Nat.mem_primeFactors.mp (hMem hp0)
    have hp2 := (Finset.mem_erase.mp hp0).1
    have hp3 : p≠3 := fun he => h.noThree (he ▸ hpP.2.1)
    exact small_prime_certificate ⟨p,hlt⟩ hpP.1 hp2 hp3
  have hcard : L.card≤9 := by have hc := Finset.card_le_card hL; norm_num at hc; exact hc
  have hExp {p : ℕ} (hp : p∈P) : s p≤s 2+1 := by
    have hp2 := (Nat.mem_primeFactors.mp (hMem hp)).1.two_le
    have hh : 2^s p<2^(s 2+1) := ((Nat.pow_le_pow_left hp2 _).trans (h.high p (Or.inr (hMem hp)))).trans_lt (M_lt_double_two h)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hh).le
  have hBigExp {p : ℕ} (hp : p∈H) : s p≤(s 2+1)/5 := by
    have hlarge : 37≤p := by have := (Finset.mem_filter.mp hp).2; omega
    have hle : (2^5)^s p≤p^s p := Nat.pow_le_pow_left (by norm_num; omega) _
    rw [←pow_mul] at hle
    have hh := hle.trans_lt ((h.high p (Or.inr (hMem (Finset.mem_filter.mp hp).1))).trans_lt (M_lt_double_two h))
    have hhh := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hh
    omega
  have hprodL : (∏ p ∈ L,s p)≤(s 2+1)^9 := calc
    _ ≤ (s 2+1)^L.card := Finset.prod_le_pow_card L s _ fun p hp=>hExp (Finset.mem_filter.mp hp).1
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard
  have hprodH : (∏ p ∈ H,s p)≤4^((s 2+1)/5) :=
    Odd2.product_coprime_le_four_pow H s _
      (fun p hp=>s_pos h (Or.inr (hMem (Finset.mem_filter.mp hp).1))) (fun p hp=>hBigExp hp)
      (fun p hp q hq hne=>odd_coprime h
        (hMem (Finset.mem_filter.mp hp).1) (hMem (Finset.mem_filter.mp hq).1)
        (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
        (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1 hne)
  have hsplit : (∏ p ∈ L,s p)*(∏ p ∈ H,s p)=∏ p ∈ P,s p :=
    Finset.prod_filter_mul_prod_filter_not P (fun p=>p<37) s
  change (∏ p ∈ P,s p)≤_
  rw [←hsplit]
  exact Nat.mul_le_mul hprodL hprodH

private theorem polynomial_step (u : ℕ) (hu : 1000≤u) :
    (u+11)^9≤2*(u+1)^9 := by
  have hle : 100*(u+11)≤101*(u+1) := by omega
  have hp := Nat.pow_le_pow_left hle 9
  simp only [Nat.mul_pow] at hp
  norm_num at hp
  omega

set_option exponentiation.threshold 1100 in
theorem exponential_cutoff (u : ℕ) (hu : 1000≤u) :
    13*(u+1)^9*4^((u+1)/5)<2^(u/2-1) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hsmall : u<1010
    · interval_cases u <;> norm_num
    · let v := u-10
      have hv : 1000≤v := by dsimp [v]; omega
      have hlt : v<u := by dsimp [v]; omega
      have hp := ih v hlt hv
      have he : u/2-1=(v/2-1)+5 := by dsimp [v]; omega
      have hm : (u+1)/5=(v+1)/5+2 := by dsimp [v]; omega
      have hvu : u+1=v+11 := by dsimp [v]; omega
      rw [he,hm,hvu,pow_add,pow_add]
      have hpoly := polynomial_step v hv
      calc
        _ ≤ 32*(13*(v+1)^9*4^((v+1)/5)) := by
          calc
            _ ≤ 13*(2*(v+1)^9)*(4^((v+1)/5)*4^2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
            _ = _ := by ring
        _ < 32*2^(v/2-1) := Nat.mul_lt_mul_of_pos_left hp (by decide)
        _ = _ := by norm_num [mul_comm]

set_option exponentiation.threshold 1100 in
theorem localized_cutoff {k B M s} (h : GapData k B M s) : k<2^1000 := by
  have hu : s 2<1000 := by
    by_contra! hlarge
    have H := gap_Product h
    have HP : k.sqrt<13*(∏ p ∈ B.primeFactors.erase 2,s p) := by
      by_cases h2 : 2∈B.primeFactors
      · rw [←Finset.prod_erase_mul _ s h2,←mul_assoc] at H
        exact Nat.lt_of_mul_lt_mul_right H
      · rw [Finset.erase_eq_of_notMem h2]
        exact lt_of_le_of_lt (by have hs:=s_pos h (Or.inl rfl); nlinarith) H
    have Hprod:=odd_product_bound h
    have Hcut:=exponential_cutoff (s 2) hlarge
    have hlow : 2^(s 2/2-1)≤k.sqrt := by
      apply Nat.le_sqrt'.mpr
      rw [←pow_mul]
      have hlo : 2^(s 2/2-1)*2 ≤ 2^s 2 := by
        rw [←pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have HH : 2^(s 2/2-1)*2 ≤ 2*k := by
        have H2:=h.high 2 (Or.inl rfl)
        exact hlo.trans (H2.trans (M_lt_two_k h).le)
      have hpow : 2^((s 2/2-1)*2+1) ≤ 2^s 2 := Nat.pow_le_pow_right (by decide) (by omega)
      have H2 := h.high 2 (Or.inl rfl)
      rw [pow_succ] at hpow
      have H3 := hpow.trans (H2.trans (M_lt_two_k h).le)
      omega
    have hprod' := Nat.mul_le_mul_left 13 Hprod
    simp only [←mul_assoc] at hprod'
    omega
  exact (h.low 2 (Or.inl rfl)).trans_le (Nat.pow_le_pow_right (by decide) hu.le)

#print axioms power_product_bound
#print axioms localized_cutoff
end BalancedBetaThree
