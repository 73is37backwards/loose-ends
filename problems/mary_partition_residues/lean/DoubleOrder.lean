module

public import problems.mary_partition_residues.lean.AllOrder
public import problems.mary_partition_residues.lean.Support

@[expose] public section

namespace AllSmooth
open SmoothOdd

/-- Congruences for the unreset double digit followed by reset determine the
2-adic and odd-prime parts of its multiplier. -/
theorem double_coefficient {m d G : ℕ} (hm : 4≤m) (_H : Supported m d)
    (h2 : G ≡ 1+2*m [MOD 4*m])
    (hpOdd : ∀ p : ℕ, p.Prime → p∣d → p≠2 → G ≡ 1+m*(p-2) [MOD m*p]) :
    ∃ C, G=1+m*C ∧ C%4=2 ∧
      ∀ p, p.Prime → p∣d → p≠2 → ¬p∣C := by
  have hG1 : G ≡ 1 [MOD m] := by
    have h := h2.of_dvd (dvd_mul_left m 4)
    exact h.trans (by simp [Nat.ModEq,Nat.add_mod])
  have hGpos : 1≤G := by
    change G%m=1%m at hG1
    have hm1 : 1<m := by omega
    rw [Nat.mod_eq_of_lt hm1] at hG1
    exact hG1 ▸ Nat.mod_le G m
  have hmC := (Nat.modEq_iff_dvd' hGpos).mp hG1.symm
  let C := (G-1)/m
  have hC : G=1+m*C := by have hh : m*C=G-1 := Nat.mul_div_cancel' hmC; omega
  refine ⟨C,hC,?_,?_⟩
  · have hh := h2
    rw [hC, mul_comm 4 m,mul_comm 2 m] at hh
    have hc := Nat.ModEq.mul_left_cancel' (by omega : m≠0) (Nat.ModEq.add_left_cancel' 1 hh)
    exact hc
  · intro p hp hpd hp2 hpc
    have hpgt : 3≤p := (hp.odd_iff).mp (hp.odd_of_ne_two hp2)
    have h := hpOdd p hp hpd hp2
    rw [hC] at h
    have hh := Nat.ModEq.mul_left_cancel' (by omega : m≠0) (Nat.ModEq.add_left_cancel' 1 h)
    have h0 := Nat.modEq_zero_iff_dvd.mpr hpc
    have hsub : p∣p-2 := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans h0)
    have h2d : p∣2 := by
      have he : p-2+2=p := by omega
      have hpdd : p∣p-2+2 := he ▸ dvd_refl p
      exact (Nat.dvd_add_iff_right hsub).mpr hpdd
    have hle := Nat.le_of_dvd (by decide : 0<2) h2d
    omega

theorem double_odd_lifts {m d G : ℕ} (hm : 4≤m) (hd : Odd d) (H : Supported m d)
    (h2 : G ≡ 1+2*m [MOD 4*m])
    (hpOdd : ∀ p : ℕ, p.Prime → p∣d → p≠2 → G ≡ 1+m*(p-2) [MOD m*p]) (s : ℕ) :
    ∃ n>0, G^n ≡ 1+m*s [MOD m*d] := by
  obtain ⟨C,hC,hC4,hCp⟩ := double_coefficient hm H h2 hpOdd
  have hCd : d.Coprime C := by
    apply Nat.coprime_of_dvd
    intro p hp hpd
    have hp2 : p≠2 := by
      intro he; subst p
      have hh := Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr hd) hpd (dvd_refl 2)
      omega
    exact hCp p hp hpd hp2
  rw [hC]
  exact SmoothOdd.powers_cover_positive (by omega) hd H hCd s

theorem double_even_lifts {m d G : ℕ} (hm : 4≤m) (h4 : 4∣m) (hdpos : 0<d)
    (hde : Even d) (H : Supported m d) (h2 : G ≡ 1+2*m [MOD 4*m])
    (hpOdd : ∀ p : ℕ, p.Prime → p∣d → p≠2 → G ≡ 1+m*(p-2) [MOD m*p]) (s : ℕ) :
    ∃ n>0, G^n ≡ 1+2*m*s [MOD m*d] := by
  obtain ⟨C,hC,hC4,hCp⟩ := double_coefficient hm H h2 hpOdd
  let c := C/2
  let e := d/2
  have hc : C=2*c := by dsimp [c]; omega
  have hco : c%2=1 := by dsimp [c]; omega
  have he : d=2*e := by obtain ⟨k,hk⟩ := hde; dsimp [e]; omega
  have hepos : 0<e := by omega
  have hed : e∣d := ⟨2,by rw [mul_comm,he]⟩
  have hE : Supported (2*m) e := fun p hp hpe => dvd_mul_of_dvd_right (H p hp (hpe.trans hed)) _
  have hcE : e.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hpe hpc
    by_cases hp2 : p=2
    · subst p
      have hz := Nat.dvd_iff_mod_eq_zero.mp hpc
      omega
    · exact hCp p hp (hpe.trans hed) hp2 (by rw [hc]; exact dvd_mul_of_dvd_right hpc _)
  have hm4 : 4∣2*m := dvd_mul_of_dvd_right h4 _
  have h := powers_cover_positive (by omega : 0<2*m) hm4 hepos hE hcE s
  obtain ⟨n,hn,hh⟩ := h
  refine ⟨n,hn,?_⟩
  rw [hC,hc,show m*(2*c)=2*m*c by ring,he,show m*(2*e)=2*m*e by ring]
  exact hh

end AllSmooth
