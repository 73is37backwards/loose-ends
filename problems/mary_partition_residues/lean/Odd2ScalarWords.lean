module

public import problems.mary_partition_residues.lean.Targets
public import problems.mary_partition_residues.lean.EffectiveOrder
public import problems.mary_partition_residues.lean.MaryEffective

@[expose] public section

namespace Odd2Scalar
open SmoothOdd

/-- A word uses effective digit indices j in [1,m], where the actual digit is j-1. -/
def valid (m : ℕ) (w : List ℕ) : Prop := ∀ j∈w, 1≤j ∧ j≤m

def value (F : ℕ→ℕ) (w : List ℕ) : ℕ := (w.map F).prod

theorem scalar_word {m e : ℕ} {F : ℕ→ℕ} (hm : 3≤m) (he : Odd e) (H : Supported m e)
    (hFmod : ∀ j,1≤j→j≤m→F j≡j [MOD m])
    (hFp : ∀ p : ℕ,p.Prime→p∣e→F p≡p [MOD m*p])
    (hFminus : ∀ p : ℕ,p.Prime→p∣e→F (m-1)≡2*m-1 [MOD m*p])
    (r : ℕ) : ∃ w : List ℕ, valid m w ∧ value F w ≡ r [MOD m*e] := by
  have aux (d : ℕ) : d∣e → ∀ r : ℕ, ∃ w : List ℕ, valid m w ∧ value F w ≡ r [MOD m*d] := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd r
      have hodd : Odd d := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_left hd (Nat.coprime_two_right.mpr he))
      have hpos : 0<d := hodd.pos
      have hsupp : Supported m d := supported_of_dvd H hd
      by_cases hunit : r.Coprime d
      · obtain ⟨j,s,hj1,hj2,hjs⟩ := unit_witness (by omega) hpos hsupp hFmod hunit
        obtain ⟨k,hk,hpow⟩ := effective_powers_cover hm hodd hsupp
          (hFmod _ (by omega) (by omega)) (fun p hp hpd=>hFminus p hp (hpd.trans hd)) s
        let w := j :: List.replicate (2*k) (m-1)
        refine ⟨w,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|hi
          · exact ⟨hj1,hj2⟩
          · have := List.eq_of_mem_replicate hi
            omega
        · have hv : value F w = F j*(F (m-1)^2)^k := by
            simp [value,w,List.map_replicate,List.prod_replicate,pow_mul]
          rw [hv]
          exact (hpow.mul_left (F j)).trans hjs
      · obtain ⟨p,d',x,hp1,hpm,hp,hpodd,helt,hepos,heodd,hes,hpe,hpx⟩ :=
          nonunit_witness (by omega) hpos hsupp hodd
          (fun p hp hpd=>hFp p hp (hpd.trans hd)) hunit
        have hpd' : d'∣d := ⟨p,by rw [mul_comm,hpe]⟩
        have hpd : p∣d := ⟨d',hpe.symm⟩
        obtain ⟨w,hwv,hw⟩ := ih d' helt (hpd'.trans hd) x
        have hFpd : p∣F p := by
          have hh := (hFp p hp (hpd.trans hd)).of_dvd (dvd_mul_left p m)
          exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
        obtain ⟨a,ha⟩ := hFpd
        refine ⟨p::w,?_,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|hj
          · exact ⟨by omega,hpm⟩
          · exact hwv j hj
        · have hh := (hw.mul_left a).mul_left' p
          rw [show p*(m*d')=m*d by rw [← hpe]; ring,← mul_assoc,← mul_assoc,← ha] at hh
          simpa [value] using hh.trans hpx
  exact aux e (dvd_refl _) r

theorem value_odd_digits {F : ℕ→ℕ} {m : ℕ} {w : List ℕ} (hm : 2∣m)
    (hFmod : ∀ j,1≤j→j≤m→F j≡j [MOD m]) (hw : valid m w)
    (hodd : Odd (value F w)) : ∀ j∈w,Odd j := by
  intro j hj
  have hd : F j∣value F w := by
    unfold value
    exact List.dvd_prod (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have ho : Odd (F j) := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_left hd (Nat.coprime_two_right.mpr hodd))
  have hh := (hFmod j (hw j hj).1 (hw j hj).2).of_dvd hm
  rw [Nat.ModEq,Nat.odd_iff.mp ho] at hh
  exact Nat.odd_iff.mpr hh.symm

theorem value_unit_digits {F : ℕ→ℕ} {m e : ℕ} {w : List ℕ}
    (hFmod : ∀ j,1≤j→j≤m→F j≡j [MOD m]) (hw : valid m w)
    (hu : (value F w).Coprime (m*e)) : ∀ j∈w,j.Coprime m := by
  intro j hj
  have hd : F j∣value F w := by
    unfold value
    exact List.dvd_prod (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have hf : (F j).Coprime m := (hu.coprime_dvd_left hd).of_dvd_right (dvd_mul_right m e)
  exact coprime_of_modeq (fun p hp hpd => hpd) (hFmod j (hw j hj).1 (hw j hj).2).symm hf

theorem value_odd_of_target {F : ℕ→ℕ} {m e r : ℕ} {w : List ℕ}
    (hm : 2∣m) (hr : Odd r) (hw : value F w≡r [MOD m*e]) : Odd (value F w) := by
  have h := hw.of_dvd (hm.trans (dvd_mul_right m e))
  rw [Nat.ModEq,Nat.odd_iff.mp hr] at h
  exact Nat.odd_iff.mpr h

theorem value_unit_of_target {F : ℕ→ℕ} {m e r : ℕ} {w : List ℕ}
    (hr : r.Coprime (m*e)) (hw : value F w≡r [MOD m*e]) : (value F w).Coprime (m*e) :=
  coprime_of_modeq (fun _ _ hpd=>hpd) hw hr

/-- The arithmetic of effective digits, uniform in every positive reset length. -/
theorem effective_minus_one_any {m p N : ℕ} (hm : 3≤m) (hp : Odd p) (hpm : p∣m)
    (hN : 1≤N) : Mary.effective m (by omega) N (m-1) ≡ 2*m-1 [MOD m*p] := by
  have hm0 : m≡0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
  have he : 2*EvenAry.tri (m-2)+3*m=m*m+2 := by
    rw [Mary.two_tri]
    have h1 : m=(m-2)+2 := by omega
    calc
      (m-2)*(m-2+1)+3*m = (m-2)*(m-2+1)+3*((m-2)+2) := by rw [← h1]
      _ = ((m-2)+2)*((m-2)+2)+2 := by ring
      _ = m*m+2 := by rw [← h1]
  have hh : 2*EvenAry.tri (m-2) ≡ 2 [MOD p] := by
    have hh1 : 3*m ≡ 0 [MOD p] := by simpa using hm0.mul_left 3
    have hh2 : m*m+2 ≡ 2 [MOD p] := by simpa using (hm0.mul hm0).add (Nat.ModEq.refl 2)
    rw [← he] at hh2
    exact Nat.ModEq.add_right_cancel hh1 (by simpa using hh2)
  have ht0 : EvenAry.tri (m-2) ≡ 1 [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hp) (by simpa using hh)
  have heff := Mary.effective_mod_prime m (by omega) p hp hpm N (m-1) hN ⟨by omega,by omega⟩
  rw [show m-1-1=m-2 by omega] at heff
  have ht := ht0.mul_left' m
  have hh' : m-1+m*EvenAry.tri (m-2) ≡ m-1+m [MOD m*p] := by
    simpa using (Nat.ModEq.refl (m-1)).add ht
  exact heff.trans (by rwa [show m-1+m=2*m-1 by omega] at hh')

theorem effective_word {m e N : ℕ} (hm : 3≤m) (he : Odd e) (H : Supported m e) (hN : 1≤N) (r : ℕ) :
    ∃ w : List ℕ, valid m w ∧ value (Mary.effective m (by omega) N) w ≡ r [MOD m*e] :=
  scalar_word hm he H
    (fun j hj hj' => Mary.effective_mod_base m (by omega) N j ⟨hj,hj'⟩)
    (fun p hp hpd => Mary.effective_prime_eq m (by omega) p (hp.odd_of_ne_two (by
      intro h; subst p; exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr hpd))) (H p hp hpd) N hN)
    (fun p hp hpd => effective_minus_one_any hm (hp.odd_of_ne_two (by
      intro h; subst p; exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr hpd))) (H p hp hpd) hN)
    r

end Odd2Scalar
