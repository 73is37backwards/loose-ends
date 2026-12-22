module

public import problems.augmented_happy_functions.lean.HappyDigits

@[expose] public section
namespace Happy
theorem choose_j {h z : ℕ} (hh : 0 < h) (he : h%2=0) (hz : z%2=0) :
    ∃ j < h, h ∣ z+2*j := by
  let a := z%h
  have ha : a<h := Nat.mod_lt _ hh
  have h2 : 2 ∣ h := Nat.dvd_of_mod_eq_zero he
  have hae : a%2=0 := by
    change z%h%2=0
    rw [Nat.mod_mod_of_dvd z h2, hz]
  let j := (h-a)/2
  have hj : 2*j=h-a := by
    dsimp [j]
    omega
  have hzd : h*(z/h)+a=z := Nat.div_add_mod z h
  refine ⟨j, by omega, z/h+1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem gap_reduce {b c x y : ℕ} (hb:3≤b)(hodd:b%2=1)(hxy:x<y) :
    ∃ n₁ n₂ a, S b c (S b c (y+n₁)+n₂)=a ∧
      S b c (S b c (x+n₁)+n₂)=a+(y-x)%2 := by
  let h := b-1
  let w := y-x
  let e := w%2
  let z := D b (w-1)
  have hh : 0 < h := by dsimp [h]; omega
  have hhe : h%2=0 := by dsimp [h]; omega
  have hw : 0 < w := by dsimp [w]; omega
  have he : e < 2 := Nat.mod_lt _ (by decide)
  have hz : (z+1+e)%2=0 := by
    have hz' : z%2=(w-1)%2 := D_parity hodd
    dsimp [e]
    omega
  obtain ⟨j,hjh,hjd⟩ := choose_j hh hhe hz
  let r := x+w+z+2*j+3
  have hrdef : r=x+w+z+2*j+3 := rfl
  have hbr : r < b^r := Nat.lt_pow_self (by omega)
  have hpow : 0 < b^r := by positivity
  have hbig : x+1 ≤ (j+1)*b^r := by
    have hm := Nat.le_mul_of_pos_left (b^r) (by omega : 0 < j+1)
    omega
  have hwlt : w-1 < b^r := by omega
  let n₁ := (j+1)*b^r-1-x
  have hx : x+n₁ = (j+1)*b^r-1 := by dsimp [n₁]; omega
  have hy : y+n₁ = (j+1)*b^r+(w-1) := by dsimp [n₁,w] at *; omega
  have hxl : (j+1)*b^r-1 = (b^r-1)+b^r*j := by
    rw [Nat.add_mul, Nat.one_mul, mul_comm j]
    omega
  have hxa : S b c (x+n₁) = c+r*h^2+j^2 := by
    rw [hx,hxl,S,D_append (by omega) (by omega),D_pow_sub_one (by omega),D_digit (by dsimp [h] at hjh; omega)]
    dsimp [h]
    ring
  have hya : S b c (y+n₁) = c+(j+1)^2+z := by
    rw [hy,show (j+1)*b^r+(w-1)=(w-1)+b^r*(j+1) by ring,S,D_append (by omega) hwlt,D_digit (by dsimp [h] at hjh; omega : j+1<b)]
    dsimp [z]
    ring
  let X := S b c (y+n₁)
  let Y := S b c (x+n₁)
  have hR : r ≤ r*h^2 := by
    simpa [mul_comm] using Nat.le_mul_of_pos_left r (pow_pos hh 2)
  have hYX : X+e ≤ Y := by
    change S b c (y+n₁)+e ≤ S b c (x+n₁)
    rw [hxa,hya]
    have h1 : (j+1)^2=j^2+2*j+1 := by ring
    rw [h1]
    omega
  have hgap : Y-X = r*h^2-(z+1+2*j) := by
    dsimp [X,Y]; rw [hxa,hya]
    have h1 : (j+1)^2=j^2+2*j+1 := by ring
    rw [h1]
    omega
  have hdiv : h ∣ Y-X-e := by
    have hhdiv : h ∣ r*h^2 := by use r*h; ring
    have hzdiv : h ∣ z+1+2*j+e := by simpa [add_assoc,add_comm,add_left_comm] using hjd
    have hhsub := Nat.dvd_sub hhdiv hzdiv
    rw [hgap]
    convert hhsub using 1; omega
  obtain ⟨v,hv⟩ := hdiv
  have hgap' : Y-X=h*v+e := by omega
  let R := X+b*v+e+v+1
  have hRdef : R=X+b*v+e+v+1 := rfl
  have hbR : R < b^R := Nat.lt_pow_self (by omega)
  have hvl : v < b^R := by omega
  have hbvl : b*v+e < b^R := by omega
  let n₂ := b^R+v-X
  have hn₂ : X+n₂=b^R+v := by dsimp [n₂]; omega
  have hn₂' : Y+n₂=b^R+b*v+e := by
    dsimp [n₂]
    have h1 : h*v+v=b*v := by dsimp [h]; rw [Nat.mul_sub_right_distrib, Nat.one_mul]; have := Nat.le_mul_of_pos_left v (by omega : 0<b); omega
    omega
  have hD1 : D b (X+n₂)=1+D b v := by
    rw [hn₂,add_comm,show b^R=b^R*1 by simp,D_append (by omega) hvl,D_digit (by omega : 1<b)]
    ring
  have hD2 : D b (Y+n₂)=1+D b v+e := by
    rw [hn₂',add_assoc,add_comm (b^R),show b^R=b^R*1 by simp,D_append (by omega) hbvl,D_digit (by omega : 1<b)]
    rw [add_comm (b*v),show b*v=b^1*v by simp,D_append (by omega) (by rw [pow_one]; omega),D_digit (by omega) ]
    have : e^2=e := by interval_cases e <;> decide
    rw [this]
    omega
  refine ⟨n₁,n₂,c+1+D b v,?_,?_⟩
  · change c+D b (X+n₂)=_
    omega
  · change c+D b (Y+n₂)=_
    dsimp [w,e] at *
    omega

end Happy
