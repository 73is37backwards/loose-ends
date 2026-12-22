module

public import problems.mary_partition_residues.lean.Odd2ScalarWords
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Odd2Scalar
open SmoothOdd

/-- Solve a scalar equation after factoring out a divisor that is common
to both the modulus and the target. -/
theorem solve_factor {p n a r : ℕ} (hN:0<n) (ha:a.Coprime n) :
    ∃ z, p*a*z≡p*r [MOD p*n] := by
  obtain ⟨z,hz⟩ := OddAryArithmetic.affine_witness n a 0 r hN ha
  rw [add_zero] at hz
  exact ⟨z,by simpa [mul_assoc] using hz.mul_left' p⟩

theorem solve_two {m e r : ℕ} {F : ℕ→ℕ}
    (_hm:3≤m) (hm4:m%4=2) (he:Odd e) (H:Supported m e)
    (hF:F 2≡2 [MOD m]) (hr:2∣r) :
    ∃ z,F 2*z≡r [MOD m*e] := by
  let d := m/2
  have hm2 : 2*d=m := by omega
  have hd : 0<d := by omega
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  have hepos : 0<e := he.pos
  have hdiv : 2∣F 2 :=
    Nat.modEq_zero_iff_dvd.mp ((hF.of_dvd (show 2∣m from ⟨d,hm2.symm⟩)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl 2)))
  obtain ⟨a,ha⟩ := hdiv
  have ha1 : a≡1 [MOD d] := by
    rw [ha,←hm2,show (2:ℕ)=2*1 by decide] at hF
    exact Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0) hF
  have hcop : a.Coprime (d*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpn
    have hpd : p∣d := by
      rcases hp.dvd_mul.mp hpn with hpd|hpe
      · exact hpd
      · have hpm := H p hp hpe
        rw [←hm2] at hpm
        rcases hp.dvd_mul.mp hpm with hp2|hpd
        · exact False.elim (hp.not_dvd_one (Nat.eq_one_of_dvd_coprimes
            (Nat.coprime_two_right.mpr he) hpe hp2 ▸ dvd_refl p))
        · exact hpd
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((ha1.of_dvd hpd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa)))
  obtain ⟨s,hs⟩ := hr
  obtain ⟨z,hz⟩ := solve_factor (p:=2) (r:=s) (Nat.mul_pos hd hepos) hcop
  rw [←ha,←hs,←mul_assoc,hm2] at hz
  exact ⟨z,hz⟩

theorem solve_three_six {e r : ℕ} {F : ℕ→ℕ} (he:Odd e) (H:Supported 6 e)
    (hF:F 3≡3 [MOD 18]) (hr:3∣r) (hro:Odd r) :
    ∃ z, Odd z ∧ F 3*z≡r [MOD 6*e] := by
  have hdiv : 3∣F 3 :=
    Nat.modEq_zero_iff_dvd.mp ((hF.of_dvd (by decide : 3∣18)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl 3)))
  obtain ⟨a,ha⟩ := hdiv
  have ha1 : a≡1 [MOD 6] := by
    rw [ha,show (18:ℕ)=3*6 by decide,show (3:ℕ)=3*1 by decide] at hF
    exact Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0) hF
  have hcop : a.Coprime (2*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpn
    have hp6 : p∣6 := by
      rcases hp.dvd_mul.mp hpn with hp2|hpe
      · exact hp2.trans (by decide : 2∣6)
      · exact H p hp hpe
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((ha1.of_dvd hp6).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa)))
  obtain ⟨s,hs⟩ := hr
  obtain ⟨z,hz⟩ := solve_factor (p:=3) (r:=s) (Nat.mul_pos (by decide : 0<2) he.pos) hcop
  rw [←ha,←hs,←mul_assoc] at hz
  norm_num at hz
  have hz' : F 3*z≡r [MOD 6*e] := hz
  have hodd : Odd (F 3*z) := by
    have hh := hz'.of_dvd (show 2∣6*e by exact dvd_mul_of_dvd_left (by decide : 2∣6) e)
    rw [Nat.ModEq,Nat.odd_iff.mp hro] at hh
    exact Nat.odd_iff.mpr hh
  exact ⟨z,(Nat.odd_mul.mp hodd).2,hz'⟩

theorem solve_five_six {e r : ℕ} {F : ℕ→ℕ} (he:Odd e) (H:Supported 6 e)
    (hF:F 5≡5 [MOD 6]) (hr:r.Coprime (6*e)) :
    ∃ z,z.Coprime (6*e) ∧ F 5*z≡r [MOD 6*e] := by
  have hcop : (F 5).Coprime (6*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpn
    have hp6 : p∣6 := by rcases hp.dvd_mul.mp hpn with h|h; exact h; exact H p hp h
    have hp5 := Nat.modEq_zero_iff_dvd.mp ((hF.of_dvd hp6).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa))
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 5 6) hp5 hp6)
  obtain ⟨z,hz⟩ := OddAryArithmetic.affine_witness (6*e) (F 5) 0 r
    (Nat.mul_pos (by decide : 0<6) he.pos) hcop
  rw [add_zero] at hz
  have hc : (F 5*z).Coprime (6*e) := coprime_of_modeq (fun _ _ h=>h) hz hr
  exact ⟨z,hc.coprime_dvd_left (dvd_mul_left _ _),hz⟩

/-- Action of a digit word on any state space, preserving its additive structure. -/
def wordHom {S : Type*} [AddMonoid S] (E : ℕ→S→+S) : List ℕ→S→+S
  | [] => AddMonoidHom.id S
  | j::w => (wordHom E w).comp (E j)

theorem word_projection {S : Type*} [AddMonoid S] {m n : ℕ} (E : ℕ→S→+S)
    (P : S→+ZMod n) (F : ℕ→ℕ)
    (hE : ∀ j,1≤j→j≤m→∀ s,P (E j s)=(F j:ZMod n)*P s)
    (w : List ℕ) (hw : valid m w) (s : S) :
    P (wordHom E w s)=(value F w:ZMod n)*P s := by
  induction w generalizing s with
  | nil => simp [wordHom,value]
  | cons j w ih =>
    have hj := hw j (by simp)
    have hw' : valid m w := fun i hi=>hw i (List.mem_cons_of_mem j hi)
    change P (wordHom E w (E j s))=(value F (j::w):ZMod n)*P s
    rw [ih hw',hE j hj.1 hj.2]
    simp [value,Nat.cast_mul]
    ring

theorem select_projection {S : Type*} [AddMonoid S] {m e N : ℕ}
    (hm : 3≤m) (he : Odd e) (H : Supported m e) (hN : 1≤N)
    (E : ℕ→S→+S) (P : S→+ZMod (m*e))
    (hE : ∀ j,1≤j→j≤m→∀ s,P (E j s)=
      (Mary.effective m (by omega) N j:ZMod (m*e))*P s)
    (s : S) (z : ℕ) :
    ∃ w : List ℕ, valid m w ∧
      value (Mary.effective m (by omega) N) w≡z [MOD m*e] ∧
      P (wordHom E w s)=(z:ZMod (m*e))*P s := by
  obtain ⟨w,hw,hv⟩ := effective_word hm he H hN z
  refine ⟨w,hw,hv,?_⟩
  rw [word_projection E P _ hE w hw s]
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hv]


theorem effective_seed_two {m e N r : ℕ} (hm:3≤m) (hm4:m%4=2) (he:Odd e)
    (H:Supported m e) (hN:1≤N) (hr:2∣r) :
    ∃ w : List ℕ, valid m w ∧ Mary.effective m (by omega) N 2 *
      value (Mary.effective m (by omega) N) w ≡ r [MOD m*e] := by
  let F := Mary.effective m (by omega) N
  have hF : F 2≡2 [MOD m] := Mary.effective_mod_base m (by omega) N 2 ⟨by omega,by omega⟩
  obtain ⟨z,hz⟩ := solve_two hm hm4 he H hF hr
  obtain ⟨w,hw,hv⟩ := effective_word hm he H hN z
  exact ⟨w,hw,(hv.mul_left (F 2)).trans hz⟩

theorem effective_seed_three_six {e N r : ℕ} (he:Odd e) (H:Supported 6 e) (hN:1≤N)
    (hr:3∣r) (hro:Odd r) :
    ∃ w : List ℕ, valid 6 w ∧ (∀ j∈w,Odd j) ∧ Mary.effective 6 (by omega) N 3 *
      value (Mary.effective 6 (by omega) N) w ≡ r [MOD 6*e] := by
  let F := Mary.effective 6 (by omega) N
  have hf : F 3≡3 [MOD 18] :=
    Mary.effective_prime_eq 6 (by decide) 3 (by decide) (by decide) N hN
  obtain ⟨z,hzo,hz⟩ := solve_three_six he H hf hr hro
  obtain ⟨w,hw,hv⟩ := effective_word (m:=6) (by omega) he H hN z
  have hodd := value_odd_of_target (by decide : 2∣6) hzo hv
  have ho := value_odd_digits (by decide : 2∣6)
    (fun j hj hj' => Mary.effective_mod_base 6 (by decide) N j ⟨hj,hj'⟩) hw hodd
  exact ⟨w,hw,ho,(hv.mul_left (F 3)).trans hz⟩

theorem effective_seed_five_six {e N r : ℕ} (he:Odd e) (H:Supported 6 e) (hN:1≤N)
    (hr:r.Coprime (6*e)) :
    ∃ w : List ℕ, valid 6 w ∧ (∀ j∈w,j.Coprime 6) ∧ Mary.effective 6 (by omega) N 5 *
      value (Mary.effective 6 (by omega) N) w ≡ r [MOD 6*e] := by
  let F := Mary.effective 6 (by omega) N
  have hf : F 5≡5 [MOD 6] := Mary.effective_mod_base 6 (by decide) N 5 ⟨by decide,by decide⟩
  obtain ⟨z,hzc,hz⟩ := solve_five_six he H hf hr
  obtain ⟨w,hw,hv⟩ := effective_word (m:=6) (by omega) he H hN z
  have hc := value_unit_of_target hzc hv
  have hu := value_unit_digits
    (fun j hj hj' => Mary.effective_mod_base 6 (by decide) N j ⟨hj,hj'⟩) hw hc
  exact ⟨w,hw,hu,(hv.mul_left (F 5)).trans hz⟩

/-- A scalar seed selector works simultaneously on all states with the
same odd-component seed value. -/
theorem apply_seed_word {S : Type*} [AddMonoid S] {m e N j r : ℕ} (hm:3≤m)
    (E : ℕ→S→+S) (P : S→+ZMod (m*e))
    (hE : ∀ i, 1 ≤ i → i ≤ m → ∀ s,P (E i s)=
      (Mary.effective m (by omega) N i:ZMod (m*e))*P s)
    (w : List ℕ) (hw : valid m w)
    (hval : Mary.effective m (by omega) N j * value (Mary.effective m (by omega) N) w ≡ r [MOD m*e])
    (s : S) (hs : P s=(Mary.effective m (by omega) N j:ZMod (m*e))) :
    P (wordHom E w s)=(r:ZMod (m*e)) := by
  rw [word_projection E P _ hE w hw s,hs,←Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa only [Nat.mul_comm] using hval)

end Odd2Scalar
