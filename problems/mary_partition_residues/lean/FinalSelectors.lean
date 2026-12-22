module

public import problems.mary_partition_residues.lean.Targets
public import problems.mary_partition_residues.lean.DoubleOrder

@[expose] public section

namespace AllSmooth
open SmoothOdd

theorem lift_witness {M e J r : ℕ} (hm : 0<M) (he : 0<e) (hJ : J.Coprime e)
    (hr : J ≡ r [MOD M]) : ∃ s, J*(1+M*s) ≡ r [MOD M*e] := by
  let R := r+M*e*(J+1)
  have hRmod : R ≡ r [MOD M*e] := by simp [R,Nat.ModEq]
  have hRge : J≤R := by
    have hh : 1≤M*e := Nat.mul_pos hm he
    have hh' : J+1≤M*e*(J+1) := by simpa using Nat.mul_le_mul_right (J+1) hh
    dsimp [R]; omega
  have hdiv : M∣R-J := (Nat.modEq_iff_dvd' hRge).mp (hr.trans (hRmod.of_dvd (dvd_mul_right M e)).symm)
  let q := (R-J)/M
  have hRq : R=J+M*q := by have hh : M*q=R-J := Nat.mul_div_cancel' hdiv; omega
  obtain ⟨s,hs⟩ := OddAryArithmetic.affine_witness e J 0 q he hJ
  rw [add_zero] at hs
  refine ⟨s,?_⟩
  rw [show J*(1+M*s)=J+M*(J*s) by ring]
  exact (((hs.mul_left' M).add_left J).trans (by rwa [← hRq]))

private theorem choose_digit {m r : ℕ} (hm : 0<m) : ∃ j, 1≤j ∧ j≤m ∧ j≡r [MOD m] := by
  let R:=r+m
  have hR : 0<R := by dsimp [R]; omega
  let j := (R-1)%m+1
  let q := (R-1)/m
  have hj : 1≤j ∧ j≤m := by have hh := Nat.mod_lt (R-1) hm; dsimp [j]; omega
  have he : R=j+m*q := by have hh := Nat.mod_add_div (R-1) m; dsimp [j,q]; omega
  have hh : R ≡ r [MOD m] := by simp [R,Nat.ModEq]
  have hjR : j ≡ R [MOD m] := by
    rw [he]
    simp [Nat.ModEq,Nat.add_mod]
  exact ⟨j,hj.1,hj.2,hjR.trans hh⟩

theorem final_odd_witness {m d r : ℕ} (hm : 0<m) (hd : 0<d) (H : Supported m d)
    (hr : r.Coprime d) : ∃ j s, 1≤j ∧ j≤m ∧ j*(1+m*s) ≡ r [MOD m*d] := by
  obtain ⟨j,hj1,hj2,hjr⟩ := choose_digit (r:=r) hm
  obtain ⟨s,hs⟩ := lift_witness hm hd (coprime_of_modeq H hjr hr) hjr
  exact ⟨j,s,hj1,hj2,hs⟩

theorem final_even_witness {m d r : ℕ} {J : ℕ→ℕ} (hm : 0<m) (hmE : Even m)
    (hd : 0<d) (hdE : Even d) (H : Supported m d) (hr : r.Coprime d)
    (hJ : ∀ j,1≤j → j<m → Odd j → J j ≡ j+m [MOD 2*m]) :
    ∃ j s, 1≤j ∧ j<m ∧ Odd j ∧
      (j*(1+2*m*s) ≡ r [MOD m*d] ∨ J j*(1+2*m*s) ≡ r [MOD m*d]) := by
  obtain ⟨j,hj1,hj2,hjr⟩ := choose_digit (r:=r) hm
  have hd2 : 2∣d := even_iff_two_dvd.mp hdE
  have hm2 : 2∣m := even_iff_two_dvd.mp hmE
  have hrO : Odd r := Nat.coprime_two_right.mp (hr.of_dvd_right hd2)
  have hjO : Odd j := by
    have h := hjr.of_dvd hm2
    rw [Nat.ModEq,Nat.odd_iff.mp hrO] at h
    exact Nat.odd_iff.mpr h
  have hjlt : j<m := by
    by_contra h
    have he : j=m := by omega
    rw [he] at hjO
    have h1 := Nat.odd_iff.mp hjO
    obtain ⟨k,hk⟩ := hmE
    omega
  let e := d/2
  have he : d=2*e := by obtain ⟨k,hk⟩ := hdE; dsimp [e]; omega
  have hepos : 0<e := by omega
  have hed : e∣d := ⟨2,by rw [mul_comm,he]⟩
  have heS : Supported (2*m) e := fun p hp hpe => dvd_mul_of_dvd_right (H p hp (hpe.trans hed)) _
  have hre : r.Coprime e := hr.of_dvd_right hed
  let z := r%(2*m)
  have hz : z<2*m := Nat.mod_lt _ (by omega)
  have hzm : z%m=j := by
    dsimp [z]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)]
    change j%m=r%m at hjr
    rw [← hjr,Nat.mod_eq_of_lt hjlt]
  have hzchoice : z=j ∨ z=j+m := by
    have h := Nat.mod_add_div z m
    rw [hzm] at h
    have hh : z/m<2 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hz)
    have heq : z/m=0 ∨ z/m=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hh)
    rcases heq with heq|heq <;> simp [heq] at h <;> omega
  have hzr : z≡r [MOD 2*m] := Nat.mod_mod _ _
  rcases hzchoice with hzj|hzj
  · rw [hzj] at hzr
    have hjc := coprime_of_modeq heS hzr hre
    obtain ⟨s,hs⟩ := lift_witness (by omega : 0<2*m) hepos hjc hzr
    exact ⟨j,s,hj1,hjlt,hjO,Or.inl (by rw [he,show m*(2*e)=2*m*e by ring]; exact hs)⟩
  · rw [hzj] at hzr
    have hJr := (hJ j hj1 hjlt hjO).trans hzr
    have hJc := coprime_of_modeq heS hJr hre
    obtain ⟨s,hs⟩ := lift_witness (by omega : 0<2*m) hepos hJc hJr
    exact ⟨j,s,hj1,hjlt,hjO,Or.inr (by rw [he,show m*(2*e)=2*m*e by ring]; exact hs)⟩

end AllSmooth
