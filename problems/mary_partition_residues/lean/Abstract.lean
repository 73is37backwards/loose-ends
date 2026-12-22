module

public import problems.mary_partition_residues.lean.Targets
public import problems.mary_partition_residues.lean.EffectiveOrder

@[expose] public section

namespace SmoothOdd

/-- Abstract digit operations at a fixed top modulus, used simultaneously for
all its divisors. The same reset, scalar multipliers and index transformations
are used at every precision. -/
structure Model (m D : ℕ) where
  B : ℕ → ℕ
  Valid : ℕ → ℕ → Prop
  F : ℕ → ℕ
  E : ℕ → ℕ → ℕ
  R : ℕ → ℕ
  h0 : B 0=1
  hvalid0 : ∀ d, d∣D → Valid d 0
  heff : ∀ d, d∣D → ∀ t j, 1≤j → j≤m → Valid d t →
    Valid d (E t j) ∧ B (E t j) ≡ F j*B t [MOD m*d]
  hemono : ∀ t j, 1≤j → j≤m → t≤E t j
  hegrow : ∀ t, t<E t (m-1)
  hreset : ∀ d, d∣D → ∀ t, Valid d (R t)
  hrkeep : ∀ d, d∣D → ∀ t, Valid d t → B (R t)≡B t [MOD m*d]
  hrgrow : ∀ t, 0<t → t<R t
  hFmod : ∀ j, 1≤j → j≤m → F j ≡ j [MOD m]
  hFp : ∀ p : ℕ, p.Prime → p∣D → F p ≡ p [MOD m*p]
  hFminus : ∀ p : ℕ, p.Prime → p∣D → F (m-1) ≡ 2*m-1 [MOD m*p]

variable {m D : ℕ} (hm : 3≤m) (M : Model m D)
include hm

/-- Repeated pairs of the digit m-2 realize the cyclic subgroup. -/
theorem cycle_run {d : ℕ} (hd : d∣D) (k : ℕ) :
    ∃ t, (0<k→0<t) ∧ M.Valid d t ∧ M.B t ≡ (M.F (m-1)^2)^k [MOD m*d] := by
  induction k with
  | zero => exact ⟨0,by omega,M.hvalid0 _ hd,by simp [M.h0,Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨t,ht,hv,hB⟩ := ih
    let j := m-1
    have hj : 1≤j ∧ j≤m := by dsimp [j]; omega
    obtain ⟨h1,h1B⟩ := M.heff _ hd t j hj.1 hj.2 hv
    obtain ⟨h2,h2B⟩ := M.heff _ hd (M.E t j) j hj.1 hj.2 h1
    have hpos : 0<M.E (M.E t j) j := by
      have := M.hegrow t
      have := M.hegrow (M.E t j)
      dsimp [j] at *
      omega
    refine ⟨_,fun _=>hpos,h2,?_⟩
    have he := h2B.trans ((h1B.trans (hB.mul_left (M.F j))).mul_left (M.F j))
    rw [pow_succ] 
    exact he.trans (by dsimp [j]; rw [show M.F (m-1)*(M.F (m-1)*(M.F (m-1)^2)^k) = (M.F (m-1)^2)^k * M.F (m-1)^2 by ring])

/-- At every divisor precision a positive zero-prefix witness exists. -/
theorem abstract_positive (hD : Odd D) (H : Supported m D) :
    ∀ d, d∣D → ∀ r, ∃ t>0, M.Valid d t ∧ M.B t ≡ r [MOD m*d] := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd r
    have hodd : Odd d := Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_left hd (Nat.coprime_two_right.mpr hD))
    have hpos : 0<d := hodd.pos
    have hsupp : Supported m d := supported_of_dvd H hd
    by_cases hunit : r.Coprime d
    · obtain ⟨j,s,hj1,hj2,hjs⟩ := unit_witness (by omega) hpos hsupp M.hFmod hunit
      obtain ⟨k,hk,hpow⟩ := effective_powers_cover hm hodd hsupp (M.hFmod _ (by omega) (by omega))
        (fun p hp hpd => M.hFminus p hp (hpd.trans hd)) s
      obtain ⟨t,ht,hvalid,htB⟩ := cycle_run hm M hd k
      obtain ⟨hnew,hnewB⟩ := M.heff _ hd t j hj1 hj2 hvalid
      refine ⟨M.E t j,lt_of_lt_of_le (ht hk) (M.hemono t j hj1 hj2),hnew,?_⟩
      exact hnewB.trans (((htB.trans hpow).mul_left _).trans hjs)
    · obtain ⟨p,e,x,hp1,hpm,hp,hpodd,helt,hepos,heodd,hes,hpe,hpx⟩ :=
        nonunit_witness (by omega) hpos hsupp hodd (fun p hp hpd => M.hFp p hp (hpd.trans hd)) hunit
      have hed : e∣d := ⟨p,by rw [mul_comm,hpe]⟩
      have heD : e∣D := hed.trans hd
      obtain ⟨t,ht,hvt,hBt⟩ := ih e helt heD x
      have hRvl := M.hreset d hd t
      have hRBl := (M.hrkeep e heD t hvt).trans hBt
      have hRpos := lt_trans ht (M.hrgrow t ht)
      obtain ⟨hnew,hnewB⟩ := M.heff d hd (M.R t) p (by omega) hpm hRvl
      have hpd : p∣d := ⟨e,hpe.symm⟩
      have hFpd : p∣M.F p := by
        have hh := (M.hFp p hp (hpd.trans hd)).of_dvd (dvd_mul_left p m)
        exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
      obtain ⟨a,ha⟩ := hFpd
      have hmul := (hRBl.mul_left a).mul_left' p
      rw [show p*(m*e)=m*d by rw [← hpe]; ring,← mul_assoc,← mul_assoc,← ha] at hmul
      exact ⟨M.E (M.R t) p,lt_of_lt_of_le hRpos (M.hemono _ _ (by omega) hpm),hnew,(hnewB.trans hmul).trans hpx⟩

/-- Arbitrarily large witnesses at the top precision. -/
theorem abstract_unbounded (hD : Odd D) (H : Supported m D) (r N : ℕ) :
    ∃ t≥N, M.B t ≡ r [MOD m*D] ∧ M.Valid D t := by
  obtain ⟨t,ht,htv,htB⟩ := abstract_positive hm M hD H D (dvd_refl D) r
  have h : ∀ n : ℕ, ∃ t'>0, n≤t' ∧ M.Valid D t' ∧ M.B t'≡r [MOD m*D] := by
    intro n
    induction n with
    | zero => exact ⟨t,ht,by omega,htv,htB⟩
    | succ n ih =>
      obtain ⟨u,hu,hn,huv,huB⟩ := ih
      have hug := M.hrgrow u hu
      exact ⟨M.R u,lt_trans hu hug,by omega,M.hreset D (dvd_refl D) u,
        (M.hrkeep D (dvd_refl D) u huv).trans huB⟩
  obtain ⟨u,_,hu,huv,huB⟩ := h N
  exact ⟨u,hu,huB,huv⟩

end SmoothOdd
