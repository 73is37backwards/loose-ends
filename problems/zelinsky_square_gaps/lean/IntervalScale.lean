module

public import Mathlib.Tactic

@[expose] public section

namespace ZelinskyTau
theorem interval_scale (n p : ℕ) (hp : 0<p) (hn : 2^20*p^2≤n) :
    ∃ x h D : ℕ, 2≤D ∧ 16*(x+h)≤D^3 ∧ 16*D≤h ∧
      ∀ m, x<m → m≤x+h → n^2<p*m ∧ p*m<(n+1)^2 ∧ m≤(n+1)^2 := by
  let x := n^2/p
  let h := n/p
  let D := n/(16*p)
  have hnpos : 0<n := by nlinarith
  have hp16 : 0<16*p := by positivity
  have hD : 2≤D := by
    change 2≤n/(16*p)
    apply (Nat.le_div_iff_mul_le hp16).mpr
    have hh : p≤p^2 := by nlinarith
    nlinarith
  have hDsmall : D*(16*p)≤n := Nat.div_mul_le_self n (16*p)
  have hDlarge : n≤32*p*D := by
    have hh := Nat.mod_add_div n (16*p)
    have hrem := Nat.mod_lt n hp16
    change n%(16*p)+(16*p)*D=n at hh
    calc
      n ≤ 16*p*(D+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ 16*p*(2*D) := Nat.mul_le_mul_left _ (by omega)
      _=32*p*D := by ring
  have hh : 16*D≤h := by
    change 16*D≤n/p
    apply (Nat.le_div_iff_mul_le hp).mpr
    convert hDsmall using 1
    ring
  have hx : p*x≤n^2 := by simpa [x,Nat.mul_comm] using Nat.div_mul_le_self (n^2) p
  have hhp : p*h≤n := by simpa [h,Nat.mul_comm] using Nat.div_mul_le_self n p
  have hp_sum : p*(x+h)≤2*n^2 := by
    rw [Nat.mul_add]
    nlinarith [hx,hhp]
  have hSize : 16*(x+h)≤D^3 := by
    have hA : 32*(32*p)^3*n^2≤p*n^3 := by
      calc
        32*(32*p)^3*n^2 = (p*(2^20*p^2))*n^2 := by ring
        _ ≤ (p*n)*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hn)
        _ = p*n^3 := by ring
    have hB := Nat.pow_le_pow_left hDlarge 3
    have hC := hA.trans (Nat.mul_le_mul_left p hB)
    rw [mul_pow] at hC
    have hCancel : (32*p)^3*(32*n^2)≤(32*p)^3*(p*D^3) := by
      convert hC using 1 <;> ring
    have hN : 32*n^2≤p*D^3 := Nat.le_of_mul_le_mul_left hCancel (by positivity)
    have hhFinal : p*(16*(x+h)) ≤ p*D^3 := by
      calc
        p*(16*(x+h)) = 16*(p*(x+h)) := by ring
        _ ≤ 16*(2*n^2) := Nat.mul_le_mul_left _ hp_sum
        _ ≤ p*D^3 := by convert hN using 1; ring
    exact Nat.le_of_mul_le_mul_left hhFinal hp
  refine ⟨x,h,D,hD,hSize,hh,?_⟩
  intro m hm hm'
  have hlo : n^2<p*m := by 
    simpa [x,Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp (show n^2/p<m from hm)
  have hhi : p*m<(n+1)^2 := by
    have hmU := Nat.mul_le_mul_left p hm'
    rw [Nat.mul_add] at hmU
    nlinarith [hx,hhp]
  have hm_le : m≤(n+1)^2 := by
    have h : m ≤ p*m := by nlinarith
    omega
  exact ⟨hlo,hhi,hm_le⟩
end ZelinskyTau
