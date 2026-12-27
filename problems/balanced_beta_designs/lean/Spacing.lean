module

public import problems.balanced_beta_designs.lean.Mass
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace BalancedBeta
open Finset
open scoped Classical

/-- Prime divisibility of a finite product forces divisibility of a factor. -/
theorem prime_dvd_prod_factor {ι : Type*} (P : Finset ι) (f : ι→ℕ) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ ∏ i∈P,f i) : ∃ i∈P,p∣f i := by
  classical
  induction P using Finset.induction_on with
  | empty => simp at hd; exact (hp.ne_one hd).elim
  | insert i P hi ih =>
    rw [Finset.prod_insert hi] at hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact ⟨i,Finset.mem_insert_self _ _,hd⟩
    · obtain ⟨j,hj,hjd⟩:=ih hd
      exact ⟨j,Finset.mem_insert_of_mem hj,hjd⟩

/-- A localized unit exponent can only be a large factor itself. The right
factor group can contain repetitions and its cardinality is the upper bound. -/
theorem unit_count_of_factorization {ι τ : Type*} {P : Finset ℕ} {s : ℕ→ℕ}
    {k F : ℕ} (L : Finset ι) (H : Finset τ) (f : ι→ℕ) (g : τ→ℕ)
    (hP : ∀ p∈P,p.Prime ∧ p∣F) (hloc : ∀ p∈P,k<p^s p)
    (hF : F∣(∏ i∈L,f i)*(∏ j∈H,g j))
    (hL : ∀ i∈L,0<f i ∧ f i≤k) (hH : ∀ j∈H,0<g j ∧ g j<2*k) :
    (unitExponents P s).card≤H.card := by
  classical
  have hsub : unitExponents P s⊆H.image g := by
    intro p hp
    obtain ⟨hp0,hs⟩:=Finset.mem_filter.mp hp
    have hl := hloc p hp0
    rw [hs,pow_one] at hl
    obtain ⟨hpp,hpd⟩:=hP p hp0
    rcases hpp.dvd_mul.mp (hpd.trans hF) with hd|hd
    · obtain ⟨i,hi,hdi⟩:=prime_dvd_prod_factor L f hpp hd
      have H1:=Nat.le_of_dvd (hL i hi).1 hdi
      have H2:=(hL i hi).2
      omega
    · obtain ⟨j,hj,hdj⟩:=prime_dvd_prod_factor H g hpp hd
      obtain ⟨t,ht⟩:=hdj
      have H1:=(hH j hj).1
      have H2:=(hH j hj).2
      have htpos : 0<t := by
        by_contra! h
        have hz : t=0:=by omega
        rw [hz,mul_zero] at ht
        omega
      have htone : t=1 := by
        by_contra! hne
        have hg := Nat.mul_le_mul_left p (show 2≤t by omega)
        rw [←ht] at hg
        omega
      exact Finset.mem_image.mpr ⟨j,hj,by simpa [htone] using ht⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A gap between distinct d-th powers with d≥3, expressed without radicals. -/
theorem cube_width_gap {k x y d : ℕ} (hd:3≤d) (hxy:x<y) (hl:k<x^d) :
    27*k^2 < (y^d-x^d)^3 := by
  obtain ⟨e,rfl⟩ : ∃ e,d=e+3 := ⟨d-3,by omega⟩
  have hx : 0<x := by
    by_contra! h
    have hz : x=0:=by omega
    rw [hz] at hl
    simp at hl
  have hp : x^e*(x+1)^3≤y^e*y^3 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _) (Nat.pow_le_pow_left (by omega) _)
  have he : x^e*(x+1)^3=x^(e+3)+3*x^(e+2)+3*x^(e+1)+x^e := by
    rw [pow_add,pow_add,pow_add]
    ring
  rw [he,←pow_add] at hp
  have hdiff : 3*x^(e+2)≤y^(e+3)-x^(e+3) := by omega
  have h1 : k^2 < (x^(e+3))^2 := Nat.pow_lt_pow_left hl (by decide)
  have h2 : (x^(e+3))^2 ≤ (x^(e+2))^3 := by
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right hx (by omega)
  have h3 := Nat.mul_lt_mul_of_pos_left (h1.trans_le h2) (by decide : 0<27)
  have h4 := Nat.pow_le_pow_left hdiff 3
  rw [mul_pow] at h4
  norm_num at h4
  exact h3.trans_le h4

/-- Localization in a width whose cube is at most 27 k² implies no pair of
exponents has a common divisor at least three. The interval has integer width
M-k-1 because its lower endpoint is excluded. -/
theorem localized_gcd_le_two {P : Finset ℕ} {s : ℕ→ℕ} {k M : ℕ}
    (hP : ∀ p∈P,p.Prime) (hpos : ∀ p∈P,0<s p)
    (hl : ∀ p∈P,k<p^s p) (hu : ∀ p∈P,p^s p≤M)
    (hwidth : (M-k-1)^3≤27*k^2) :
    ∀ p∈P,∀ q∈P,p≠q→Nat.gcd (s p) (s q)≤2 := by
  intro p hp q hq hpq
  let d := Nat.gcd (s p) (s q)
  by_contra! hneg
  have hd : 3≤d := by dsimp [d]; omega
  obtain ⟨i,hi⟩:=Nat.gcd_dvd_left (s p) (s q)
  obtain ⟨j,hj⟩:=Nat.gcd_dvd_right (s p) (s q)
  change s p=d*i at hi
  change s q=d*j at hj
  have hp' : p^s p=(p^i)^d := by rw [hi,Nat.mul_comm d i,pow_mul]
  have hq' : q^s q=(q^j)^d := by rw [hj,Nat.mul_comm d j,pow_mul]
  have hne : p^s p≠q^s q := by
    intro he
    exact hpq ((hP p hp).pow_inj' (hP q hq) (hpos p hp).ne' (hpos q hq).ne' he).1
  have hbase : p^i≠q^j := fun he=>hne (hp'.trans (he ▸ hq'.symm))
  have hlp:=hl p hp
  have hlq:=hl q hq
  have hup:=hu p hp
  have huq:=hu q hq
  rw [hp'] at hlp hup
  rw [hq'] at hlq huq
  rcases lt_or_gt_of_ne hbase with hlt|hgt
  · have H := cube_width_gap hd hlt hlp
    have hdiff : (q^j)^d-(p^i)^d≤M-k-1 := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hdiff 3).trans hwidth)) H
  · have H := cube_width_gap hd hgt hlq
    have hdiff : (p^i)^d-(q^j)^d≤M-k-1 := by omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hdiff 3).trans hwidth)) H

/-- Counting odd localized prime squares: if the squared interval width is
at most 16 N² k, there are at most N square exponents. The prime 2 is excluded
by k≥4, and the argument allows equality in the width bound. -/
theorem square_count_of_width {P : Finset ℕ} {s : ℕ→ℕ} {k M N : ℕ}
    (hk : 4≤k) (hN:0<N) (hP : ∀ p∈P,p.Prime)
    (hl : ∀ p∈P,k<p^s p) (hu : ∀ p∈P,p^s p≤M)
    (hwidth : (M-k-1)^2≤16*N^2*k) : (squareExponents P s).card≤N := by
  classical
  let C := squareExponents P s
  change C.card≤N
  by_contra! hc
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  let l := C.min' hC
  let u := C.max' hC
  have hlC : l∈C := Finset.min'_mem _ _
  have huC : u∈C := Finset.max'_mem _ _
  have hmin (p : ℕ) (hp:p∈C) : l≤p := Finset.min'_le _ _ hp
  have hmax (p : ℕ) (hp:p∈C) : p≤u := Finset.le_max' _ _ hp
  have hpodd (p : ℕ) (hp:p∈C) : p%2=1 := by
    obtain ⟨hpP,he⟩:=Finset.mem_filter.mp hp
    have hlo := hl p hpP
    rw [he] at hlo
    have hp2 : p≠2 := by
      intro heq
      rw [heq] at hlo
      norm_num at hlo
      omega
    exact Nat.odd_iff.mp ((hP p hpP).odd_of_ne_two hp2)
  have hsub : C.image (fun p=>p/2)⊆Finset.Icc (l/2) (u/2) := by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (hmin p hp),Nat.div_le_div_right (hmax p hp)⟩
  have hinj : Set.InjOn (fun p : ℕ=>p/2) C := by
    intro p hp q hq he
    have hpo:=hpodd p hp
    have hqo:=hpodd q hq
    change p/2=q/2 at he
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Nat.card_Icc] at hcard
  have hlodd := hpodd l hlC
  have huodd := hpodd u huC
  have hd : 2*N≤u-l := by omega
  have hlu : l≤u := hmin u huC
  have hmul : (2*N)*(2*l)≤(u-l)*(u+l) := Nat.mul_le_mul hd (by omega)
  have he : (u-l)*(u+l)+l^2=u^2 := by
    let v := u-l
    have hv : u=v+l := by dsimp [v]; omega
    change v*(u+l)+l^2=u^2
    rw [hv]
    ring
  have hgap : 4*N*l≤u^2-l^2 := by
    have hscale : (2*N)*(2*l)=4*N*l := by ring
    rw [hscale] at hmul
    omega
  obtain ⟨hlP,hlE⟩:=Finset.mem_filter.mp hlC
  obtain ⟨huP,huE⟩:=Finset.mem_filter.mp huC
  have hl2 := hl l hlP
  have hu2 := hu u huP
  rw [hlE] at hl2
  rw [huE] at hu2
  have hdiff : u^2-l^2≤M-k-1 := by omega
  have h1 : (4*N*l)^2≤(M-k-1)^2 := Nat.pow_le_pow_left (hgap.trans hdiff) 2
  rw [mul_pow,mul_pow] at h1
  have h2 : 16*N^2*k<16*N^2*l^2 := Nat.mul_lt_mul_of_pos_left hl2 (by positivity)
  norm_num at h1
  exact (not_lt_of_ge (h1.trans hwidth)) h2

#print axioms unit_count_of_factorization
#print axioms localized_gcd_le_two
#print axioms square_count_of_width
end BalancedBeta
