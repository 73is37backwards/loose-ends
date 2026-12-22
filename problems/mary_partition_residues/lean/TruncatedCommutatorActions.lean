module

public import problems.mary_partition_residues.lean.TruncatedWordActions
public import problems.mary_partition_residues.lean.TruncatedTableBridge

@[expose] public section

noncomputable section
namespace EvenAry.Truncated

/-- Choice of a unit digit congruent to 3 modulo 4 for m≡2 modulo8. -/
theorem unit_digit_mod8_two (m : ℕ) (hm : 10≤m) (hv : m%8=2) :
    ∃ u : ℕ, 1<u ∧ u<m ∧ u%4=3 ∧ u.Coprime m ∧ (m-u).Coprime m := by
  let u := m/2-2
  have hu : 1<u ∧ u<m ∧ u%4=3 := by dsimp [u]; omega
  have huc : u.Coprime m := by
    let g := u.gcd m
    have hgu : g∣u := Nat.gcd_dvd_left u m
    have hgm : g∣m := Nat.gcd_dvd_right u m
    have hg4 : g∣4 := by
      have hd := Nat.dvd_sub hgm (dvd_mul_of_dvd_right hgu 2)
      rwa [show m-2*u=4 by dsimp [u]; omega] at hd
    have hgodd : Odd g := (Nat.odd_iff.mpr (by omega : u%2=1)).of_dvd_nat hgu
    have hgp : g.Coprime 4 := by
      rw [show 4=2^2 by decide]
      exact (Nat.coprime_two_right.mpr hgodd).pow_right _
    exact Nat.eq_one_of_dvd_coprimes hgp (dvd_refl _) hg4
  exact ⟨u,hu.1,hu.2.1,hu.2.2,huc,(Nat.coprime_self_sub_left (by omega)).mpr huc⟩

namespace MixedSetup
variable {m e a : ℕ} [NeZero m] [NeZero e]

theorem eff_unit_of_coprime (D : MixedSetup m e a) (hm : 3≤m) (ha : 3≤a)
    (hm4 : m%4=2) (hc : Odd (tri m)) (he : Odd e) (hsupp : SmoothOdd.Supported m e)
    (j : ℕ) (hj : 1≤j ∧ j≤m) (hju : j.Coprime m) :
    Function.Bijective (D.eff j) := by
  have hodd : Odd j := Nat.coprime_two_right.mp (hju.of_dvd_right (by omega : 2∣m))
  have hs : SmoothOdd.Supported m (m*e) := by
    intro p hp hpd
    rcases hp.dvd_mul.mp hpd with h|h
    · exact h
    · exact hsupp p hp h
  have hjc : j.Coprime (m*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpj hpd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hju hpj (hs p hp hpd))
  have hF := SmoothOdd.coprime_of_modeq hs
    (Mary.effective_mod_base m (by omega) D.N j hj) hjc
  have hunit := (ZMod.isUnit_iff_coprime _ _).mpr hF
  exact D.eff_unit_bijective hm ha hm4 hc he j hj hodd hunit

end MixedSetup

section GenericComm
variable {A : Type*} [AddMonoid A]

def invHom (f : A→+A) (hf : Function.Bijective f) : A→+A :=
  (AddEquiv.ofBijective f hf).symm.toAddMonoidHom

theorem invHom_left (f : A→+A) (hf : Function.Bijective f) (s : A) :
    invHom f hf (f s)=s := (AddEquiv.ofBijective f hf).symm_apply_apply s

theorem invHom_right (f : A→+A) (hf : Function.Bijective f) (s : A) :
    f (invHom f hf s)=s := (AddEquiv.ofBijective f hf).apply_symm_apply s

theorem invHom_bijective (f : A→+A) (hf : Function.Bijective f) :
    Function.Bijective (invHom f hf) := (AddEquiv.ofBijective f hf).symm.bijective

def commHom (T U Ti Ui : A→+A) : A→+A := T.comp (U.comp (Ti.comp Ui))

theorem commHom_apply (T U Ti Ui : A→+A) (s : A) :
    commHom T U Ti Ui s=T (U (Ti (Ui s))) := rfl

theorem commHom_preserve {n : ℕ} (P : A→ZMod n) (T U Ti Ui : A→+A)
    (hT : ∀ s,P (T s)=P s) (hTi : ∀ s,P (Ti s)=P s)
    (z : ZMod n) (hU : ∀ s,P (U s)=z*P s)
    (hUi : ∀ s,U (Ui s)=s) (s : A) :
    P (commHom T U Ti Ui s)=P s := by
  rw [commHom_apply,hT,hU,hTi,← hU,hUi]

theorem commHom_reach (R : A→Prop) (T U Ti Ui : A→+A)
    (hT : ∀ s,R s→R (T s)) (hU : ∀ s,R s→R (U s))
    (hTi : ∀ s,R s→R (Ti s)) (hUi : ∀ s,R s→R (Ui s)) (s : A) (hs : R s) :
    R (commHom T U Ti Ui s) := hT _ (hU _ (hTi _ (hUi _ hs)))

theorem invHom_reach [Finite A] (R : A→Prop) (f : A→+A) (hf : Function.Bijective f)
    (hR : ∀ s,R s→R (f s)) (s : A) (hs : R s) : R (invHom f hf s) := by
  apply inverse_closed R f hf hR
  rwa [invHom_right]

theorem invHom_preserve {n : ℕ} (P : A→ZMod n) (f : A→+A) (hf : Function.Bijective f)
    (hP : ∀ s,P (f s)=P s) (s : A) : P (invHom f hf s)=P s := by
  rw [← hP,invHom_right]

end GenericComm

end EvenAry.Truncated
