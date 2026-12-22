module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic

@[expose] public section
namespace SullivanMeanLimit

theorem independence_iff {N q b : ℕ} (hq : 1 < q) (hb : q < b) (hN : b < N) :
    (N/q)*(N/b)=N*(N/(Nat.lcm q b)) ↔ q ∣ N ∧ q.Coprime b ∧ q ∣ N/b := by
  have hqp : 0 < q := by omega
  have hbp : 0 < b := by omega
  have hNp : 0 < N := by omega
  have hqb : 0 < q*b := Nat.mul_pos hqp hbp
  constructor
  · intro H
    let l := Nat.lcm q b
    let d := Nat.gcd q b
    have hl : 0 < l := Nat.lcm_pos hqp hbp
    have hd : 0 < d := Nat.gcd_pos_of_pos_left b hqp
    have hld : d*l = q*b := Nat.gcd_mul_lcm q b
    let k := N/l
    have hk : 0 < k := by
      by_contra! h
      have hh : k=0 := Nat.eq_zero_of_le_zero h
      have h' : (N/q)*(N/b) = N*k := H
      rw [hh,mul_zero] at h'
      have h1 : 0<N/q := Nat.div_pos (by omega) hqp
      have h2 : 0<N/b := Nat.div_pos (by omega) hbp
      exact (Nat.ne_of_gt (Nat.mul_pos h1 h2)) h'
    have hmul := Nat.mul_le_mul (Nat.div_mul_le_self N q) (Nat.div_mul_le_self N b)
    have hbound : k*(q*b) ≤ N := by
      have h1 : (N*k)*(q*b) ≤ N*N := by
        calc
          (N*k)*(q*b) = ((N/q)*q)*((N/b)*b) := by
            rw [← show (N/q)*(N/b)=N*k from H]; ring
          _ ≤ N*N := hmul
      have h2 : N*(k*(q*b)) ≤ N*N := by simpa [mul_assoc] using h1
      exact Nat.le_of_mul_le_mul_left h2 hNp
    have hc : d=1 := by
      by_contra h
      have hd' : 2≤d := by omega
      have hnext : N < (k+1)*l := by
        exact (Nat.div_lt_iff_lt_mul hl).mp (show N/l < k+1 by dsimp [k]; omega)
      have hd1 : k+1 ≤ k*d := by
        have h1 := Nat.mul_le_mul_left k hd'
        omega
      have hle : (k+1)*l ≤ k*(q*b) := by
        calc
          (k+1)*l ≤ (k*d)*l := Nat.mul_le_mul_right l hd1
          _ = k*(q*b) := by rw [mul_assoc,hld]
      omega
    have hcop : q.Coprime b := hc
    have hl' : l=q*b := by simpa [hc] using hld
    have hk' : k=N/(q*b) := by dsimp [k]; rw [hl']
    let r := N%(q*b)
    let r1 := r/q
    let r2 := r/b
    let s1 := r%q
    have hr : r<q*b := Nat.mod_lt N hqb
    have hs : s1<q := Nat.mod_lt r hqp
    have hn : N = r + (q*b)*k := by rw [hk']; exact (Nat.mod_add_div N (q*b)).symm
    have hr1 : r=s1+q*r1 := (Nat.mod_add_div r q).symm
    have hqf : N/q = r1 + b*k := by
      rw [hn,mul_assoc,Nat.add_mul_div_left _ _ hqp]
    have hbf : N/b = r2 + q*k := by
      rw [hn,mul_comm q b,mul_assoc,Nat.add_mul_div_left _ _ hbp]
    have he : r2*(r1+b*k)=k*s1 := by
      have H' : (N/q)*(N/b)=N*k := H
      rw [hqf,hbf,hn,hr1] at H'
      nlinarith
    have hr2 : r2=0 := by
      by_contra hh
      have h1 : 1 ≤ r2 := Nat.one_le_iff_ne_zero.mpr hh
      have h2 : r1+b*k ≤ r2*(r1+b*k) := by simpa using Nat.mul_le_mul_right (r1+b*k) h1
      have h3 : s1<b := by omega
      have h4 : k*s1 < k*b := Nat.mul_lt_mul_of_pos_left h3 hk
      nlinarith
    have hs1 : s1=0 := by
      rw [hr2,zero_mul,eq_comm,mul_eq_zero] at he
      exact he.resolve_left (Nat.ne_of_gt hk)
    refine ⟨?_,hcop,?_⟩
    · refine ⟨r1+b*k,?_⟩
      rw [hn,hr1,hs1,zero_add,mul_add,mul_assoc]
    · refine ⟨k,?_⟩
      rw [hbf,hr2,zero_add]
  · rintro ⟨hd,hcop,hv⟩
    have h1 := Nat.div_mul_cancel hd
    have h2 := Nat.div_mul_cancel hv
    have h3 : Nat.lcm q b=q*b := hcop.lcm_eq_mul
    have h4 : N/(q*b)=(N/b)/q := by rw [mul_comm q b,← Nat.div_div_eq_div_mul]
    rw [h3,h4]
    calc
      (N/q)*(N/b) = (N/q)*(((N/b)/q)*q) := by rw [h2]
      _ = ((N/q)*q)*((N/b)/q) := by ring
      _ = N*((N/b)/q) := by rw [h1]
end SullivanMeanLimit
