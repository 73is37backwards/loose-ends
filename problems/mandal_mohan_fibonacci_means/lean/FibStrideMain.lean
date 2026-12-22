module

public import problems.mandal_mohan_fibonacci_means.lean.FibStrideBinet
public import problems.mandal_mohan_fibonacci_means.lean.FibStrideAssembly

@[expose] public section
open Nat Finset
namespace FibStride

theorem signedStridePrimeFamily (d k : ℕ) (hk : 0<k)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (p:ℕ) (hp:p.Prime) (h30:p%30=17)
    (hcop:Nat.Coprime (Nat.fib (2*p)) (evalRec (1:ℤ) (strideRec d k sgn)).natAbs) :
    Odd (Nat.fib (2*p)) ∧ (Nat.fib (2*p):ℤ) ∣
      ∑ i ∈ Icc 1 (Nat.fib (2*p)), sgn^i*(Nat.fib (d*i):ℤ)^k := by
  let cs := strideRec d k sgn
  let n := Nat.fib (2*p)
  have hdiv : 4*p ∣ n+1 := FibCubes.four_mul_dvd_fib_two_mul_add_one hp (Or.inl h30)
  have hodd : Odd n := by
    have h2 : 2 ∣ n+1 := dvd_trans (by exact ⟨2*p,by ring⟩) hdiv
    obtain ⟨j,hj⟩ := h2
    exact ⟨j-1, by omega⟩
  have hper := fib_even_index_period (m:=2*p) (even_two_mul p) (by omega)
  let u : ℕ → ℤ := fun i => sgn^i*(Nat.fib (d*i):ℤ)^k
  have huv : Function.Periodic (fun i => (u i : ZMod n)) (4*p) := by
    intro i
    have hf := FibCubes.fib_add_mul_period (n:=n) (T:=2*(2*p)) hper.1 hper.2 (d*i) d
    rw [show d*i+d*(2*(2*p))=d*(i+4*p) by ring] at hf
    have hs4 : (sgn : ZMod n)^(4*p)=1 := by
      rcases hs with rfl|rfl
      · simp
      · push_cast
        exact (show Even (4*p) from ⟨2*p,by ring⟩).neg_one_pow
    simp only [u, Int.cast_mul, Int.cast_pow,Int.cast_natCast, pow_add, hf, hs4,mul_one]
  have hsum : (n:ℤ) ∣ ∑ i ∈ Icc 1 n, u i := by
    apply rec_sum_divisible hdiv cs u (by simp [u, Nat.ne_of_gt hk]) huv
    · exact strideRec_annihilator d k sgn hs
    · exact hcop.symm
  exact ⟨hodd,hsum⟩

theorem finiteFailures (d k : ℕ) (hd : 0<d) (hk : 0<k)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1)
    (hc : ∀ j≤k, j=k-j → sgn*(-1)^(d*j)= -1) :
    {p : ℕ | p.Prime ∧ p%30=17 ∧
      ¬ (Odd (Nat.fib (2*p)) ∧ (Nat.fib (2*p):ℤ) ∣
        ∑ i ∈ Icc 1 (Nat.fib (2*p)), sgn^i*(Nat.fib (d*i):ℤ)^k)}.Finite := by
  have hnz : (evalRec (1:ℤ) (strideRec d k sgn)).natAbs ≠ 0 := by
    simpa using strideRec_nonzero d k hd sgn hs hc
  apply (exception_finite _ hnz).subset
  intro p hp
  exact ⟨hp.1, fun h => hp.2.2 (signedStridePrimeFamily d k hk sgn hs p hp.1 hp.2.1 h)⟩

theorem signedStrideInfinite (d k : ℕ) (hd : 0<d) (hk : 0<k)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1)
    (hc : ∀ j≤k, j=k-j → sgn*(-1)^(d*j)= -1) :
    {n : ℕ | Odd n ∧ (n:ℤ) ∣ ∑ i ∈ Icc 1 n, sgn^i*(Nat.fib (d*i):ℤ)^k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  let cs := strideRec d k sgn
  have hnz : (evalRec (1:ℤ) cs).natAbs ≠ 0 := by
    simpa [cs] using strideRec_nonzero d k hd sgn hs hc
  obtain ⟨p,hpB,hp,h30,hcop⟩ :=
    finite_exception_prime (evalRec (1:ℤ) cs).natAbs (B+8) hnz
  have hf := signedStridePrimeFamily d k hk sgn hs p hp h30 hcop
  have hB : B<Nat.fib (2*p) := by
    have := Nat.le_fib_self (n:=2*p) (by omega)
    omega
  exact ⟨Nat.fib (2*p),hf,hB⟩

theorem signedStrideInfinite_odd (d k : ℕ) (hd : 0<d) (hk : Odd k)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) :
    {n : ℕ | Odd n ∧ (n:ℤ) ∣ ∑ i ∈ Icc 1 n, sgn^i*(Nat.fib (d*i):ℤ)^k}.Infinite := by
  apply signedStrideInfinite d k hd (by obtain ⟨a,ha⟩:=hk;omega) sgn hs
  intro j hj he
  obtain ⟨a,ha⟩ := hk
  omega

theorem signedStrideInfinite_favorable (d k : ℕ) (hd : 0<d) (hk : 0<k)
    (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (hf : sgn*(-1)^(d*(k/2))= -1) :
    {n : ℕ | Odd n ∧ (n:ℤ) ∣ ∑ i ∈ Icc 1 n, sgn^i*(Nat.fib (d*i):ℤ)^k}.Infinite := by
  apply signedStrideInfinite d k hd hk sgn hs
  intro j hj he
  have : j=k/2 := by omega
  rwa [this]

theorem unsignedStrideInfinite (d k : ℕ) (hd : 0<d) (hk : 0<k)
    (h : Odd k ∨ Odd (d*(k/2))) :
    {n : ℕ | Odd n ∧ n ∣ ∑ i ∈ Icc 1 n, Nat.fib (d*i)^k}.Infinite := by
  have h' : {n : ℕ | Odd n ∧ (n:ℤ) ∣ ∑ i ∈ Icc 1 n, (1:ℤ)^i*(Nat.fib (d*i):ℤ)^k}.Infinite := by
    rcases h with ho|ho
    · exact signedStrideInfinite_odd d k hd ho 1 (Or.inl rfl)
    · apply signedStrideInfinite_favorable d k hd hk 1 (Or.inl rfl)
      simp [ho.neg_one_pow]
  convert h' using 1
  ext n
  simp only [Set.mem_ofPred_eq, one_pow, one_mul]
  norm_cast

theorem firstPowerAllStrides (d : ℕ) (hd:0<d) :
    {n : ℕ | Odd n ∧ n ∣ ∑ i ∈ Icc 1 n, Nat.fib (d*i)}.Infinite := by
  simpa using unsignedStrideInfinite d 1 hd (by decide) (Or.inl (by decide))

theorem allPowersSuitableSign (d k : ℕ) (hd : 0<d) (hk : 0<k) :
    {n : ℕ | Odd n ∧ (n:ℤ) ∣ ∑ i ∈ Icc 1 n, (favorableSign d k)^i*(Nat.fib (d*i):ℤ)^k}.Infinite := by
  apply signedStrideInfinite_favorable d k hd hk _ (favorableSign_cases d k)
  unfold favorableSign
  rcases neg_one_pow_eq_or (R:=ℤ) (d*(k/2)) with h|h <;> rw [h] <;> norm_num


end FibStride
