module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SmoothOdd

def Supported (m d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p∣d → p∣m

private theorem prime_not_dvd_C {d C p : ℕ} (H : Nat.Coprime d C) (hp : p.Prime) (hpd : p∣d) : ¬p∣C := by
  intro hpc
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes H hpd hpc)

private theorem base_unit {m d C : ℕ} (H : Supported m d) : Nat.Coprime (m*d) (1+m*C) := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpA
  have hpm : p∣m := by
    rcases hp.dvd_mul.mp hpd with h|h
    · exact h
    · exact H p hp h
  have hmC : p∣m*C := dvd_mul_of_dvd_left hpm _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left hmC).mpr hpA)

private theorem base_mod {m C : ℕ} : 1+m*C ≡ 1 [MOD m] := by simp [Nat.ModEq,Nat.add_mod]

private theorem base_difference_dvd (m C k : ℕ) : m ∣ (1+m*C)^k-1 := by
  have h := (base_mod (m:=m) (C:=C)).pow k
  have h1 : 1≤(1+m*C)^k := Nat.one_le_pow _ _ (by omega)
  exact (Nat.modEq_iff_dvd' h1).mp (by simpa using h.symm)

private theorem valuation {m C p k : ℕ} (hm : 0<m) (hC : 0<C) (hk : k≠0)
    (hp : p.Prime) (hpodd : Odd p) (hpm : p∣m) (hpc : ¬p∣C) :
    ((1+m*C)^k-1).factorization p = m.factorization p+k.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hxy : 1 < 1+m*C := by have := Nat.mul_pos hm hC; omega
  have hsub : (1+m*C)-1=m*C := by omega
  have hpn : ¬p∣1+m*C := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpm C)).mpr h)
  have he := Nat.multiplicity_pow_sub_pow (p:=p) hpodd hxy (by rw [hsub]; exact dvd_mul_of_dvd_left hpm _) hpn hk
  rw [one_pow,hsub] at he
  simp only [Nat.multiplicity_eq_factorization hp, Nat.factorization_mul hm.ne' hC.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hpc,add_zero] at he
  exact he

/-- The order criterion, valid for every odd modulus supported on the base. -/
theorem order_dvd {m d C k : ℕ} (hm : 0<m) (hdpos : 0<d) (hC : 0<C)
    (hd : Odd d) (H : Supported m d) (HC : Nat.Coprime d C) (hk : k≠0) :
    m*d ∣ (1+m*C)^k-1 ↔ d∣k := by
  have hA : 1 < 1+m*C := by have := Nat.mul_pos hm hC; omega
  have hpow : 1 < (1+m*C)^k := by simpa using Nat.pow_lt_pow_left hA hk
  have hdiff : (1+m*C)^k-1 ≠ 0 := by omega
  have hd2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd
  have hmd : m*d≠0 := Nat.mul_ne_zero hm.ne' hdpos.ne'
  have hmul := base_difference_dvd m C k
  rw [← Nat.factorization_le_iff_dvd hmd hdiff,← Nat.factorization_le_iff_dvd hdpos.ne' hk]
  rw [Nat.factorization_mul hm.ne' hdpos.ne']
  constructor
  · intro h p
    by_cases hpd : p∣d
    · by_cases hp : p.Prime
      · have hp2 : p≠2 := by
          intro he; subst p
          exact (Nat.Prime.not_dvd_one Nat.prime_two) (Nat.eq_one_of_dvd_coprimes hd2 hpd (dvd_refl 2) ▸ dvd_refl 2)
        have hv := valuation hm hC hk hp (hp.odd_of_ne_two hp2) (H p hp hpd) (prime_not_dvd_C HC hp hpd)
        have hp' := h p
        rw [Finsupp.add_apply,hv] at hp'
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · intro h p
    rw [Finsupp.add_apply]
    by_cases hpd : p∣d
    · by_cases hp : p.Prime
      · have hp2 : p≠2 := by
          intro he; subst p
          have he := Nat.eq_one_of_dvd_coprimes hd2 hpd (dvd_refl 2)
          omega
        rw [valuation hm hC hk hp (hp.odd_of_ne_two hp2) (H p hp hpd) (prime_not_dvd_C HC hp hpd)]
        exact Nat.add_le_add_left (h p) _
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd,add_zero]
      exact (Nat.factorization_le_iff_dvd hm.ne' hdiff).mpr hmul p

private theorem power_eq_mod {m d C k l : ℕ} (hm : 0<m) (hdpos : 0<d) (hC : 0<C)
    (hd : Odd d) (H : Supported m d) (HC : Nat.Coprime d C)
    (hk : k<d) (hl : l<d) (h : (1+m*C)^k ≡ (1+m*C)^l [MOD m*d]) : k=l := by
  suffices hh : ∀ a b, a<b → b<d → (1+m*C)^a ≡ (1+m*C)^b [MOD m*d] → False by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact hh k l hlt hl h
    · exact hh l k hlt hk h.symm
  intro a b hab hbd he
  let r := b-a
  have hr : r≠0 := by dsimp [r]; omega
  have hbr : b=a+r := by dsimp [r]; omega
  have hcop := (base_unit (C:=C) H).pow_right a
  rw [hbr,pow_add] at he
  have hp : (1+m*C)^r ≡ 1 [MOD m*d] := Nat.ModEq.cancel_left_of_coprime hcop (by simpa using he.symm)
  have hp1 : 1≤(1+m*C)^r := Nat.one_le_pow _ _ (by omega)
  have hdiv := (Nat.modEq_iff_dvd' hp1).mp hp.symm
  have hrd := (order_dvd hm hdpos hC hd H HC hr).mp hdiv
  have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hrd
  dsimp [r] at hge
  omega

private def coef (m C k : ℕ) := ((1+m*C)^k-1)/m
private theorem coef_spec {m C k : ℕ} (_hm : 0<m) : (1+m*C)^k=1+m*coef m C k := by
  have h := Nat.mul_div_cancel' (base_difference_dvd m C k)
  change m*coef m C k=(1+m*C)^k-1 at h
  have hp : 1≤(1+m*C)^k := Nat.one_le_pow _ _ (by omega)
  omega

/-- For an odd smooth divisor, every lift of 1 occurs at a strictly positive power. -/
theorem powers_cover_positive {m d C : ℕ} (hm : 0<m) (hd : Odd d) (H : Supported m d)
    (HC : Nat.Coprime d C) (q : ℕ) : ∃ k>0, (1+m*C)^k ≡ 1+m*q [MOD m*d] := by
  have hdpos : 0<d := hd.pos
  by_cases hd1 : d=1
  · subst d
    refine ⟨1,by omega,?_⟩
    simp [Nat.ModEq,Nat.add_mod]
  have hC : 0<C := by
    by_contra hh
    have he : C=0 := by omega
    subst C
    simp at HC
    omega
  let F : Fin d → Fin d := fun k => ⟨coef m C k.val % d,Nat.mod_lt _ hdpos⟩
  have hF : Function.Injective F := by
    intro k l he
    apply Fin.ext
    have h := congrArg Fin.val he
    change coef m C k.val ≡ coef m C l.val [MOD d] at h
    have h' : (1+m*C)^k.val ≡ (1+m*C)^l.val [MOD m*d] := by
      rw [coef_spec hm,coef_spec hm]
      exact (Nat.ModEq.refl 1).add (h.mul_left' m)
    exact power_eq_mod hm hdpos hC hd H HC k.isLt l.isLt h'
  obtain ⟨k,hk⟩ := Finite.injective_iff_surjective.mp hF ⟨q%d,Nat.mod_lt q hdpos⟩
  have hkq := congrArg Fin.val hk
  change coef m C k.val ≡ q [MOD d] at hkq
  have hp : (1+m*C)^k.val ≡ 1+m*q [MOD m*d] := by
    rw [coef_spec hm]; exact (Nat.ModEq.refl 1).add (hkq.mul_left' m)
  have hperiod : (1+m*C)^d ≡ 1 [MOD m*d] := by
    have hdiv := (order_dvd hm hdpos hC hd H HC hdpos.ne').mpr (dvd_refl d)
    have hp1 : 1≤(1+m*C)^d := Nat.one_le_pow _ _ (by omega)
    exact ((Nat.modEq_iff_dvd' hp1).mpr hdiv).symm
  refine ⟨k.val+d,by omega,?_⟩
  rw [pow_add]
  simpa using hp.mul hperiod

end SmoothOdd
