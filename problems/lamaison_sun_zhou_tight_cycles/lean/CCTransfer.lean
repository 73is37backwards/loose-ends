module
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic
@[expose] public section

namespace LSZTightCycles.ShortCycle

/-- The arithmetic consequence of published palette homomorphism closure and the
published lower bound, for a predicate expressing sharp density equality.
The conclusion is restricted to nondivisible lengths, as equality with the
positive sharp density is false at multiples of k. -/
def CCClosure (k : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ b : ℕ, k < b → P b → ∀ t s : ℕ, 1 ≤ t → ¬ k ∣ t*b+s*k → P (t*b+s*k)

/-- The new minimal-length cases, omitting the simplex k+1. -/
def CCMinima (k : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ r : ℕ, 2 ≤ r → r < k → Nat.Coprime k r → P (k+r)) ∧ P (2*k+1)

theorem cc_transfer_sameResidue {k b l : ℕ} {P : ℕ → Prop}
    (hc : CCClosure k P) (hb : k < b) (hP : P b) (hbl : b ≤ l)
    (hmod : b % k = l % k) (hn : ¬ k ∣ l) : P l := by
  have hd : k ∣ l-b := (Nat.modEq_iff_dvd' hbl).mp hmod
  obtain ⟨s, hs⟩ := hd
  have he : l = b+s*k := by
    rw [Nat.mul_comm] at hs
    omega
  have hn' : ¬ k ∣ 1*b+s*k := by simpa [←he] using hn
  have H := hc b hb hP 1 s (by omega) hn'
  rw [he]
  simpa using H

theorem cc_coprime_remainder {k l : ℕ} (h : Nat.Coprime k l) :
    Nat.Coprime k (l % k) := by
  change Nat.gcd k (l%k) = 1
  rw [Nat.gcd_comm]
  exact (Nat.gcd_rec k l).symm.trans h

theorem cc_coprime_not_dvd {k l : ℕ} (hk : 2 ≤ k) (h : Nat.Coprime k l) : ¬ k ∣ l := by
  intro hd
  have H := Nat.eq_one_of_dvd_coprimes h (dvd_refl k) hd
  omega

/-- Every length at least k+2 coprime to k follows from the minimum cases. -/
theorem cc_transfer_coprime {k l : ℕ} {P : ℕ → Prop} (hk : 3 ≤ k)
    (hc : CCClosure k P) (hm : CCMinima k P) (hl : k+2 ≤ l)
    (hcop : Nat.Coprime k l) : P l := by
  let r := l%k
  let q := l/k
  have hrlt : r<k := Nat.mod_lt _ (by omega)
  have hcr : Nat.Coprime k r := cc_coprime_remainder hcop
  have hrpos : 1≤r := by
    by_contra! h
    have he : r=0 := by omega
    rw [he] at hcr
    have H : k=1 := by simpa [Nat.Coprime] using hcr
    omega
  have hn : ¬ k∣l := cc_coprime_not_dvd (by omega) hcop
  have hdec : r+k*q=l := Nat.mod_add_div l k
  have hq : 1 ≤ q := by
    change 1 ≤ l/k
    exact (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr (by omega)
  by_cases hr1 : r=1
  · have hq2 : 2≤q := by
      by_contra! h
      have he : q=1 := by omega
      rw [he,mul_one,hr1] at hdec
      omega
    have hmul := Nat.mul_le_mul_left k hq2
    have hb : 2*k+1≤l := by omega
    apply cc_transfer_sameResidue hc (by omega : k<2*k+1) hm.2 hb _ hn
    have hrmod : l%k=1 := hr1
    rw [hrmod, Nat.mul_comm 2 k, Nat.add_comm (k*2) 1]
    simp [Nat.mod_eq_of_lt (by omega : 1<k)]
  · have hmul := Nat.mul_le_mul_left k hq
    have hb : k+r≤l := by omega
    apply cc_transfer_sameResidue hc (by omega : k<k+r) (hm.1 r (by omega) hrlt hcr) hb _ hn
    change (k+r)%k=r
    rw [Nat.add_comm k r]
    simp [Nat.mod_eq_of_lt hrlt]

/-- In prime uniformity this proves all nonzero residue classes of Problem 7.1. -/
theorem cc_transfer_prime {k l : ℕ} {P : ℕ → Prop} (hk : 3 ≤ k) (hprime : k.Prime)
    (hc : CCClosure k P) (hm : CCMinima k P) (hl : k+2 ≤ l) (hn : ¬ k ∣ l) : P l :=
  cc_transfer_coprime hk hc hm hl ((Nat.Prime.coprime_iff_not_dvd hprime).mpr hn)

theorem cc_k_minus_one_coprime (k : ℕ) (hk : 1≤k) : Nat.Coprime k (k-1) := by
  exact (Nat.coprime_self_sub_right hk).mpr (by simp)

/-- A quadratic threshold for every nonzero residue class, using the two bases
2k+1 and 2k−1 rather than only the residue-one base. -/
theorem cc_transfer_quadratic {k l : ℕ} {P : ℕ → Prop} (hk : 3 ≤ k)
    (hc : CCClosure k P) (hm : CCMinima k P) (hl : k*k ≤ l) (hn : ¬ k ∣ l) : P l := by
  let r := l%k
  have hrlt : r<k := Nat.mod_lt _ (by omega)
  have hrpos : 1≤r := by
    by_contra! h
    have he : r=0 := by omega
    apply hn
    exact Nat.dvd_iff_mod_eq_zero.mpr he
  by_cases hhalf : 2*r < k
  · let b := 2*k+1
    let B := r*b
    have hbmod : b%k=1 := by
      dsimp [b]
      rw [Nat.mul_comm 2 k, Nat.add_comm (k*2) 1]
      simp [Nat.mod_eq_of_lt (by omega : 1<k)]
    have hmod : B%k=r := by
      dsimp [B]
      rw [Nat.mul_mod, hbmod, mul_one, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hrlt
    have hnB : ¬ k ∣ B := fun h => by
      have H := Nat.dvd_iff_mod_eq_zero.mp h
      rw [hmod] at H
      omega
    have hPB : P B := by
      have H := hc b (by dsimp [b]; omega) hm.2 r 0 hrpos (by simpa [B] using hnB)
      simpa [B] using H
    have hBsmall : B < k*k := by
      have H := Nat.mul_le_mul_right k (show 2*r+1≤k by omega)
      dsimp [B,b]
      nlinarith only [H,hrlt]
    exact cc_transfer_sameResidue hc (by
      have H := Nat.mul_le_mul_right b hrpos
      dsimp [B,b] at *
      omega) hPB (hBsmall.le.trans hl) hmod hn
  · let t := k-r
    let b := 2*k-1
    let B := t*b
    have htpos : 1≤t := by dsimp [t]; omega
    have hrt : r+t=k := by dsimp [t]; omega
    have hbp : P b := by
      have H := hm.1 (k-1) (by omega) (by omega) (cc_k_minus_one_coprime k (by omega))
      have he : k+(k-1)=b := by dsimp [b]; omega
      rwa [he] at H
    have hEq : B=r+(2*t-1)*k := by
      have h₁ : B+t=2*t*k := by
        dsimp [B,b]
        calc
          (t*(2*k-1))+t = t*((2*k-1)+1) := by ring
          _ = 2*t*k := by rw [show 2*k-1+1=2*k by omega]; ring
      have h₂ : (r+(2*t-1)*k)+t=2*t*k := by
        calc
          _ = (r+t)+(2*t-1)*k := by ring
          _ = (1+(2*t-1))*k := by rw [hrt]; ring
          _ = 2*t*k := by rw [show 1+(2*t-1)=2*t by omega]
      exact Nat.add_right_cancel (h₁.trans h₂.symm)
    have hmod : B%k=r := by
      rw [hEq]
      simp [Nat.mod_eq_of_lt hrlt]
    have hnB : ¬ k ∣ B := fun h => by
      have H := Nat.dvd_iff_mod_eq_zero.mp h
      rw [hmod] at H
      omega
    have hPB : P B := by
      have H := hc b (by dsimp [b]; omega) hbp t 0 htpos (by simpa [B] using hnB)
      simpa [B] using H
    have hBsmall : B < k*k := by
      have H := Nat.mul_le_mul_right k (show 2*t≤k by dsimp [t]; omega)
      have Hlt := Nat.mul_lt_mul_of_pos_left (show b<2*k by dsimp [b]; omega) (by omega : 0<t)
      dsimp [B]
      have he : t*(2*k)=2*t*k := by ring
      rw [he] at Hlt
      exact Hlt.trans_le H
    exact cc_transfer_sameResidue hc (by
      have H := Nat.mul_le_mul_right b htpos
      dsimp [B,b] at *
      omega) hPB (hBsmall.le.trans hl) hmod hn


end LSZTightCycles.ShortCycle
