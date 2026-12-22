module

public import problems.augmented_happy_functions.lean.HappyBuildGap

@[expose] public section
namespace Happy
theorem adjacent_to_pair_core {b c a p q : ℕ} (hb:3≤b)
    (hpq:p<q)(hp:c+2*(b-1)+1≤p)
    (hbuild : ∀ R : ℕ, ∃ X Y, c+1≤X ∧ X+R≤Y ∧ D b Y=D b X+(q-p) ∧
        D b X≤2*(b-1)+1 ∧ (Y-X)%(b-1)^2=(b-1)^2-1) :
    ∃ n₁ n₂ n₃, S b c (S b c (a+1+n₁)+n₂)+n₃=p ∧
      S b c (S b c (a+n₁)+n₂)+n₃=q := by
  let h := b-1
  let B := h^2
  have hh : 0 < h := by dsimp [h]; omega
  have hB : 0 < B := pow_pos hh 2
  obtain ⟨X,Y,hX,hY,hD,hDb,hmod⟩ := hbuild ((a+1)*B)
  change (Y-X)%B=B-1 at hmod
  have hdvd : B ∣ Y-X+1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [← Nat.mod_add_mod (Y-X) B 1, hmod]
    rw [show B-1+1=B by omega]
    simp
  obtain ⟨r,hr⟩ := hdvd
  have hr' : r>a := by
    by_contra! h
    have hh := Nat.mul_le_mul_left B h
    rw [mul_comm (a+1)] at hY
    have hh' : B*a+B ≤ Y-X := by rw [Nat.mul_add, Nat.mul_one] at hY; omega
    omega
  have hbr : r<b^r := Nat.lt_pow_self (by omega)
  let n₁ := b^r-1-a
  have ha : a+n₁=b^r-1 := by dsimp [n₁]; omega
  have ha' : a+1+n₁=b^r := by dsimp [n₁]; omega
  have h1 : S b c (a+n₁)=c+r*B := by
    rw [ha,S,D_pow_sub_one (by omega)]
  have h2 : S b c (a+1+n₁)=c+1 := by
    rw [ha',S,show b^r=b^r*1 by simp,D_shift (by omega),D_digit (by omega : 1<b)]
    simp
  let n₂ := X-(c+1)
  have hn₂ : c+1+n₂=X := by dsimp [n₂]; omega
  have hn₂' : c+r*B+n₂=Y := by
    dsimp [n₂]
    rw [mul_comm] 
    omega
  let n₃ := p-(c+D b X)
  have hn₃ : c+D b X+n₃=p := by dsimp [n₃]; omega
  refine ⟨n₁,n₂,n₃,?_,?_⟩
  · rw [h2,hn₂,S]
    exact hn₃
  · rw [h1,hn₂',S,hD]
    omega


theorem adjacent_to_pair {b c a p q : ℕ} (hb:3≤b)(hodd:b%2=1)
    (hpq:p<q)(hqp:(q-p)%2=1)(hp:c+2*(b-1)+1≤p) :
    ∃ n₁ n₂ n₃, S b c (S b c (a+1+n₁)+n₂)+n₃=p ∧
      S b c (S b c (a+n₁)+n₂)+n₃=q :=
  adjacent_to_pair_core hb hpq hp (fun R => build_gap hb hodd hqp c R)
end Happy
