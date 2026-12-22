module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Tactic

@[expose] public section

namespace FiniteProjection

/-- A power of a finite monoid element is idempotent, at arbitrarily large exponents. -/
theorem exists_large_idempotent_pow {M : Type*} [Monoid M] [Finite M] (f : M) (bound : ℕ) :
    ∃ N : ℕ, bound < N ∧ f^N * f^N = f^N := by
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^n)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  let p := j-i
  have hp : 0 < p := by omega
  have hperiod : f^(i+p)=f^i := by
    rw [show i+p=j by dsimp [p]; omega]
    exact heq.symm
  have hrep (n k : ℕ) (hn : i≤n) : f^(n+p*k)=f^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc,pow_add,ih]
      calc
        f^n*f^p = f^(i+p)*f^(n-i) := by
          rw [← pow_add,← pow_add]
          congr 1
          omega
        _ = f^n := by rw [hperiod,← pow_add,show i+(n-i)=n by omega]
  let N := p*(i+bound+1)
  have hN : i+bound < N := by
    dsimp [N]
    have := Nat.mul_le_mul_right (i+bound+1) (show 1≤p by omega)
    simp only [one_mul] at this
    omega
  refine ⟨N,by omega,?_⟩
  rw [← pow_add]
  exact hrep N (i+bound+1) (by omega)

section RankOne
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
variable (e : V →ₗ[R] V) (s : V →ₗ[R] R) (H : V)
variable (he : ∀ v, e (e v)=e v) (hH : e H=H) (hs : s H=1)
variable (hdiv : ∀ v, e v=v → s v=0 → ∃ w, v=(2:R) • w)
variable (a : ℕ) (ha : (2:R)^a=0)

include he hH hs hdiv a ha

/-- If every fixed vector with zero marked coordinate is divisible by 2, the
idempotent image is a line over a ring in which 2 is nilpotent. -/
theorem fixed_line (v : V) (hv : e v=v) : v=(s v) • H := by
  have hzero (u : V) (hu : e u=u) (hsu : s u=0) :
      ∃ w : V, e w=w ∧ s w=0 ∧ u=(2:R) • w := by
    obtain ⟨z,hz⟩ := hdiv u hu hsu
    have hz' : u=(2:R) • e z := by
      calc
        u=e u := hu.symm
        _= _ := by rw [hz,map_smul]
    have hsz : (2:R)*s (e z)=0 := by
      calc
        _ = s ((2:R) • e z) := by simp
        _ = 0 := by rw [← hz',hsu]
    refine ⟨e z-(s (e z)) • H, ?_, ?_,?_⟩
    · simp [he,hH]
    · simp [hs]
    · rw [smul_sub,smul_smul,hsz,zero_smul,sub_zero]
      exact hz'
  have iter (n : ℕ) (u : V) (hu : e u=u) (hsu : s u=0) :
      ∃ w : V, e w=w ∧ s w=0 ∧ u=(2:R)^n • w := by
    induction n generalizing u with
    | zero => exact ⟨u,hu,hsu,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,hsw,huw⟩ := hzero u hu hsu
      obtain ⟨z,hz,hsz,hwz⟩ := ih w hw hsw
      refine ⟨z,hz,hsz,?_⟩
      rw [huw,hwz,smul_smul, pow_succ']
  let u := v-(s v) • H
  have hu : e u=u := by simp [u,hv,hH]
  have hsu : s u=0 := by simp [u,hs]
  obtain ⟨w,_,_,huw⟩ := iter a u hu hsu
  rw [ha,zero_smul] at huw
  exact sub_eq_zero.mp huw
end RankOne

end FiniteProjection
