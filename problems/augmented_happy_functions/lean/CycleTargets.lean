module

public import problems.augmented_happy_functions.lean.HappyDigits
public import problems.augmented_happy_functions.lean.FiniteTransfer

@[expose] public section

namespace Happy
open Function

theorem D_surj {b : ℕ} (hb : 1<b) (n : ℕ) : ∃ m, D b m=n := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨m,hm⟩:=ih
    refine ⟨1+b*m,?_⟩
    have hh := D_append (b:=b) (n:=1) (m:=m) (r:=1) hb (by simpa using hb)
    rw [pow_one] at hh
    rw [hh,D_digit hb,hm]
    omega

theorem pow_large {b : ℕ} (hb : 1<b) (M : ℕ) : M<b^(M+1) := by
  induction M with
  | zero => simpa using (show 0<b by omega)
  | succ M ih =>
    rw [pow_succ]
    have hp : 0<b^(M+1) := by positivity
    nlinarith

theorem digit_shift_lift {b c : ℕ} (hb : 1<b) : ShiftLift (S b c) := by
  intro M k
  obtain ⟨m,hm⟩ := D_surj hb k
  refine ⟨b^(M+1)*m,?_⟩
  intro t ht
  simp only [S,D_append hb (lt_of_le_of_lt ht (pow_large hb M)),hm]
  omega

def Attracted (f : ℕ→ℕ) (u x : ℕ) : Prop := ∃ k : ℕ, f^[k] x=u
def Periodic (f : ℕ→ℕ) (u : ℕ) : Prop := ∃ k : ℕ, 0<k ∧ f^[k] u=u

theorem attracted_step {f : ℕ→ℕ} {u x : ℕ} (h : Attracted f u (f x)) :
    Attracted f u x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩

theorem attracted_periodic_iterate {f : ℕ→ℕ} {u : ℕ} (hp : Periodic f u) :
    ∀ j : ℕ, Attracted f u (f^[j] u) := by
  intro j
  obtain ⟨k,hk,hper⟩:=hp
  have hm (r : ℕ) : f^[k*r] u=u := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ,Function.iterate_add_apply,hper,ih]
  have hle : j≤k*j := by nlinarith
  refine ⟨k*j-j,?_⟩
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hle,hm]

theorem S_flip {b c n : ℕ} (hb : b%2=1) (hc : c%2=1) :
    S b c n % 2 ≠ n%2 := by
  have hh : S b c n % 2 = (1+n%2)%2 := by
    rw [S,Nat.add_mod,hc,D_parity hb]
  omega

theorem pow_parity {b : ℕ} (hb : b%2=1) (r : ℕ) : b^r%2=1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ,Nat.mul_mod,ih,hb]

/-- Arbitrarily large opposite-parity elements attracted to a fixed cycle point;
the pair is ordered and its smaller value exceeds a prescribed threshold. -/
theorem large_attracted_pair {b c u : ℕ} (hb : 1<b) (hbo : b%2=1) (hco : c%2=1)
    (hu : 0<u) (hper : Periodic (S b c) u) (M : ℕ) :
    ∃ p q : ℕ, M≤p ∧ p<q ∧ p%2≠q%2 ∧ Attracted (S b c) u p ∧ Attracted (S b c) u q := by
  let p := b^(M+1)*u
  let q := b^(p+1)*S b c u
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · have hh := pow_large hb M
    dsimp [p]
    nlinarith
  · have hh := pow_large hb p
    have hpos : 0<S b c u := by unfold S; omega
    dsimp [q]
    nlinarith
  · have hp : p%2=u%2 := by
      dsimp [p]
      rw [Nat.mul_mod,pow_parity hbo]; simp
    have hq : q%2=S b c u%2 := by
      dsimp [q]
      rw [Nat.mul_mod,pow_parity hbo]; simp
    rw [hp,hq]
    exact (S_flip hbo hco).symm
  · apply attracted_step
    have he : S b c p=S b c u := by simp [p,S,D_shift hb]
    rw [he]
    simpa using attracted_periodic_iterate hper 1
  · apply attracted_step
    have he : S b c q=S b c (S b c u) := by
      unfold q
      simp only [S,D_shift hb]
    rw [he]
    simpa [Function.iterate_succ_apply'] using attracted_periodic_iterate hper 2


end Happy
