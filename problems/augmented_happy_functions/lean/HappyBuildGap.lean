module

public import problems.augmented_happy_functions.lean.HappyDigits

@[expose] public section
namespace Happy

/-- A base congruent to 1 modulo h has its powers given modulo h² by
the linear term of the binomial expansion. -/
theorem pow_mod_hsq (h t : ℕ) : (h+1)^t ≡ 1+t*h [MOD h^2] := by
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [pow_succ]
    apply (ih.mul (Nat.ModEq.refl (h+1))).trans
    rw [show (1+t*h)*(h+1)=1+(t+1)*h+t*h^2 by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

/-- The odd gap δ is produced in digit-square sums by a pair of integers
whose difference can be made arbitrarily large and −1 modulo (b−1)². -/
theorem build_gap {b δ : ℕ} (hb : 3≤b) (hbo : b%2=1) (hδ : δ%2=1)
    (c R : ℕ) :
    ∃ X Y : ℕ, c+1≤X ∧ X+R≤Y ∧ D b Y=D b X+δ ∧
      D b X≤2*(b-1)+1 ∧ (Y-X)%(b-1)^2=(b-1)^2-1 := by
  let h := b-1
  have hh : 2≤h := by omega
  have heven : h=2*(h/2) := by omega
  have hp : 0<h/2 := by omega
  have hδp : 0<δ := by omega
  let k := ((δ+1)/2)%(h/2)
  have hk : k<h/2 := Nat.mod_lt _ hp
  have hkEq : k+(h/2)*(((δ+1)/2)/(h/2))=(δ+1)/2 :=
    Nat.mod_add_div _ _
  have hhEq : h*(((δ+1)/2)/(h/2))=2*((h/2)*(((δ+1)/2)/(h/2))) := by
    calc
      _ = (2*(h/2))*(((δ+1)/2)/(h/2)) := congrArg (fun z=>z*(((δ+1)/2)/(h/2))) heven
      _ = _ := by ring
  -- Use the digit strings with the desired sums.
  let Lx := List.replicate (4*k+1) (1:ℕ)
  let Ly := List.replicate k (2:ℕ) ++ List.replicate δ (1:ℕ)
  let X0 := Nat.ofDigits b Lx
  let Y0 := Nat.ofDigits b Ly
  have hdx : Nat.digits b X0=Lx := by
    apply Nat.digits_ofDigits b (by omega)
    · intro a ha
      have := List.eq_of_mem_replicate ha
      omega
    · intro hn
      simp [Lx]
  have hdy : Nat.digits b Y0=Ly := by
    apply Nat.digits_ofDigits b (by omega)
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · have := List.eq_of_mem_replicate ha
        omega
      · have := List.eq_of_mem_replicate ha
        omega
    · intro hn
      have hne : List.replicate δ (1:ℕ)≠[] := by simp; omega
      simp [Ly,List.getLast_append_of_right_ne_nil _ _ hne]
  have hDX0 : D b X0=4*k+1 := by simp [D,hdx,Lx]
  have hDY0 : D b Y0=4*k+δ := by
    simp [D,hdy,Ly,List.map_append,List.map_replicate,List.sum_append]
    ring
  have hX0 : 1≤X0 := by
    have hh := Nat.sum_le_ofDigits Lx (p:=b) (by omega)
    have hsum : Lx.sum=4*k+1 := by simp [Lx]
    rw [hsum] at hh
    exact (by omega : 1≤4*k+1).trans hh
  have hY0 : Y0<b^(k+δ) := by
    have hlt : ∀ a∈Ly,a<b := by
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · have := List.eq_of_mem_replicate ha
        omega
      · have := List.eq_of_mem_replicate ha
        omega
    have hp := Nat.ofDigits_lt_base_pow_length (b:=b) (by omega) hlt
    simpa [Ly] using hp
  let r := Y0+c+2
  let X := b^r*X0
  have hXlarge : r≤X := by
    have hr : r<b^r := Nat.lt_pow_self (by omega : 1<b)
    have hmul := Nat.mul_le_mul_left (b^r) hX0
    simp only [mul_one] at hmul
    exact (Nat.le_of_lt hr).trans hmul
  have hDX : D b X=4*k+1 := by
    change D b (b^r*X0)=4*k+1
    rw [D_shift (by omega),hDX0]
  have hbmod : b ≡ 1 [MOD h] := by
    have he : b=h+1 := by omega
    rw [he]
    exact Nat.modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
  have hXm : X ≡ 4*k+1 [MOD h] := by
    have hX0m := Nat.ofDigits_modEq' b 1 h hbmod Lx
    rw [Nat.ofDigits_one] at hX0m
    have hh := (hbmod.pow r).mul hX0m
    simpa [X,X0,Lx] using hh
  have hYm : Y0 ≡ δ+2*k [MOD h] := by
    have hY0m := Nat.ofDigits_modEq' b 1 h hbmod Ly
    rw [Nat.ofDigits_one] at hY0m
    simpa [Y0,Ly,List.sum_append,add_comm,mul_comm] using hY0m
  have hL : δ+2*k+2 = (4*k+1)+h*(((δ+1)/2)/(h/2)) := by
    have hδEq : δ+1=2*((δ+1)/2) := by omega
    omega
  have hYX : Y0+2 ≡ X [MOD h] := by
    apply (hYm.add_right 2).trans
    rw [hL]
    exact (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)).trans hXm.symm
  have hYXle : Y0+2≤X := by omega
  obtain ⟨q,hXq⟩ := (Nat.modEq_iff_exists_eq_add hYXle).mp hYX
  let T := X+R+k+δ+1
  let t := q+h*T
  have htlarge : T≤t := by
    have hhT : T≤h*T := by simpa using Nat.mul_le_mul_right T (by omega : 1≤h)
    omega
  let Y := Y0+b^t
  have hYlarge : X+R≤Y := by
    have ht : t<b^t := Nat.lt_pow_self (by omega : 1<b)
    omega
  have hY0lt : Y0<b^t :=
    hY0.trans_le (Nat.pow_le_pow_right (by omega : 0<b) (by omega : k+δ≤t))
  have hDY : D b Y=D b X+δ := by
    have he : Y=Y0+b^t*1 := by simp [Y]
    rw [he,D_append (by omega) hY0lt,D_digit (by omega : 1<b),hDY0,hDX]
    omega
  have hYmod : Y+1 ≡ X [MOD h^2] := by
    have hhpow : b^t ≡ 1+t*h [MOD h^2] := by
      rw [show b=h+1 by omega]
      exact pow_mod_hsq h t
    have hy := (hhpow.add_left Y0).add_right 1
    have hteq : Y0+(1+t*h)+1 = X+T*h^2 := by
      rw [hXq]
      dsimp [t]
      ring
    rw [hteq] at hy
    exact hy.trans (Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _))
  have hgap : (Y-X)%(h^2)=h^2-1 := by
    have hXle : X≤Y := by omega
    have hm : h^2∣Y+1-X := (Nat.modEq_iff_dvd' (by omega : X≤Y+1)).mp hYmod.symm
    have hsum : ((Y-X)+1)%(h^2)=0 := by
      rw [show Y-X+1=Y+1-X by omega]
      exact Nat.dvd_iff_mod_eq_zero.mp hm
    have hpos : 1<h^2 := by nlinarith [hh]
    rw [Nat.add_mod,Nat.mod_eq_of_lt hpos] at hsum
    have hlt := Nat.mod_lt (Y-X) (by positivity : 0<h^2)
    by_contra! hne
    have hlt' : (Y-X)%h^2+1<h^2 := by omega
    rw [Nat.mod_eq_of_lt hlt'] at hsum
    exact Nat.succ_ne_zero _ hsum
  have hXc : c+1≤X := (by dsimp [r]; omega : c+1≤r).trans hXlarge
  refine ⟨X,Y,hXc,hYlarge,hDY,?_,hgap⟩
  rw [hDX]
  change 4*k+1≤2*h+1
  omega

end Happy
