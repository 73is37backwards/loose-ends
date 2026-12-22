module

public import problems.mary_partition_residues.lean.EvenAryCore
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace EvenAry

variable {v : ℕ} {B : ℕ → ℕ}
variable (hv : 1≤v) (hev : ∀ t, B (t+1)=B t+B ((t+1)/(2*v)))

private theorem index_grows {v t : ℕ} (hv : 1≤v) (ht : 0<t) (j : ℕ) :
    t < 2*v*t+(j-1) := by
  have h : 2*t ≤ 2*v*t := Nat.mul_le_mul_right t (by omega)
  omega

include hv hev

private theorem zero_digit {t a s : ℕ} (h : State v B t a s) :
    State v B (2*v*t) (a+2*v*s) (v*s) := by
  simpa [tri] using state_digit hv hev h (j:=1) (by omega)

/-- Every positive-index admissible state can be revisited at a larger index. -/
theorem state_grow {a s t : ℕ}
    (haSuit : v%2=0 ∧ a%2=0 → s%2=0) (ht : 0<t) (h : State v B t a s) :
    ∃ t'>t, State v B t' a s := by
  by_cases hvodd : v%2=1
  · have h1 := zero_digit hv hev h
    have h2 := zero_digit hv hev h1
    have hsum : s+v*s ≡ 0 [MOD 2] := by
      simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod,hvodd]
      omega
    have hshift := hsum.mul_left' (2*v)
    have hshift' : 2*v*(s+v*s) ≡ 0 [MOD 4*v] := by
      simpa [show 2*v*2=4*v by ring] using hshift
    have ha : a+2*v*s+2*v*(v*s) ≡ a [MOD 4*v] := by
      rw [show a+2*v*s+2*v*(v*s) = a+2*v*(s+v*s) by ring]
      simpa using (Nat.ModEq.refl a).add hshift'
    have hs : v*(v*s) ≡ s [MOD 2] := by
      simp [Nat.ModEq,Nat.mul_mod,hvodd]
    have ht1 : t<2*v*t := by simpa using index_grows hv ht 1
    have ht2 : 2*v*t < 2*v*(2*v*t) := by simpa using index_grows hv (by omega : 0<2*v*t) 1
    exact ⟨_,lt_trans ht1 ht2,state_reduce h2 ha hs⟩
  have hve : v%2=0 := by omega
  by_cases hs0 : s%2=0
  · have h1 := zero_digit hv hev h
    have hs : s ≡ 0 [MOD 2] := by simpa [Nat.ModEq] using hs0
    have hshift : 2*v*s ≡ 0 [MOD 4*v] := by
      simpa [show 2*v*2=4*v by ring] using hs.mul_left' (2*v)
    have ha : a+2*v*s ≡ a [MOD 4*v] := by simpa using (Nat.ModEq.refl a).add hshift
    have hs' : v*s ≡ s [MOD 2] := by simp [Nat.ModEq,Nat.mul_mod,hs0]
    exact ⟨_,by simpa using index_grows hv ht 1,state_reduce h1 ha hs'⟩
  have hsodd : s%2=1 := by omega
  have haodd : a%2=1 := by by_contra hh; have := haSuit ⟨hve,by omega⟩; omega
  let j := 2*v-1
  have hj : 1≤j ∧ j≤2*v := by dsimp [j]; omega
  have hjOdd : j%2=1 := by dsimp [j]; omega
  have htri : tri (j-1)%2=1 := by
    rw [tri_mod]
    have hj2 : (j-1)%4=2 := by dsimp [j]; omega
    simp [hj2]
  let a1 := j*a+2*v*s
  let s1 := v*s+tri (j-1)*a
  have ha1 : a1%2=1 := by simp [a1,Nat.add_mod,Nat.mul_mod,hjOdd,haodd]
  have hs1 : s1%2=1 := by simp [s1,Nat.add_mod,Nat.mul_mod,hve,htri,haodd]
  have h1 : State v B (2*v*t+(j-1)) a1 s1 := state_digit hv hev h hj
  have h2 := state_digit hv hev h1 hj
  have hjsq : j*j ≡ 1 [MOD 4*v] := by
    have he : j=2*(v-1)+1 := by dsimp [j]; omega
    have hvEq : v=(v-1)+1 := by omega
    have hsq : j*j=1+4*v*(v-1) := by
      calc
        j*j = (2*(v-1)+1)*(2*(v-1)+1) := by rw [he]
        _ = 1+4*((v-1)+1)*(v-1) := by ring
        _ = 1+4*v*(v-1) := by rw [← hvEq]
    rw [hsq]
    simp [Nat.ModEq,Nat.add_mod]
  have hsum : j*s+s1 ≡ 0 [MOD 2] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod,hjOdd,hsodd,hs1]
  have hshift : 2*v*(j*s+s1) ≡ 0 [MOD 4*v] := by
    simpa [show 2*v*2=4*v by ring] using hsum.mul_left' (2*v)
  have ha2 : j*a1+2*v*s1 ≡ a [MOD 4*v] := by
    rw [show j*a1+2*v*s1 = j*j*a+2*v*(j*s+s1) by dsimp [a1]; ring]
    simpa using (hjsq.mul_right a).add hshift
  have hs2 : v*s1+tri (j-1)*a1 ≡ s [MOD 2] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mul_mod,hve,htri,ha1,hsodd]
  exact ⟨_,lt_trans (index_grows hv ht j) (index_grows hv (by have := index_grows hv ht j; omega) j),state_reduce h2 ha2 hs2⟩

/-- Repeated growth yields a witness above every prescribed bound. -/
theorem state_unbounded {a s t : ℕ}
    (haSuit : v%2=0 ∧ a%2=0 → s%2=0) (ht : 0<t) (h : State v B t a s) (N : ℕ) :
    ∃ t'≥N, State v B t' a s := by
  induction N with
  | zero => exact ⟨t,by omega,h⟩
  | succ N ih =>
    obtain ⟨u,hu,huState⟩ := ih
    by_cases hNu : N+1≤u
    · exact ⟨u,hNu,huState⟩
    · by_cases hu0 : u=0
      · have : N=0 := by omega
        exact ⟨t,by omega,h⟩
      · obtain ⟨w,hw,hwState⟩ := state_grow hv hev haSuit (by omega) huState
        exact ⟨w,by omega,hwState⟩

end EvenAry
