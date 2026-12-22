module

public import problems.hosoya_star_gcd.lean.Sequence
public import problems.hosoya_star_gcd.lean.SequencePrime
public import Mathlib.Data.Int.Fib.Basic

@[expose] public section

namespace Hosoya

/-- An integer Fibonacci sequence with the prescribed values at M and M+1. -/
def centered (M x y : ℕ) (i : ℕ) : ℤ :=
  Int.fib ((i : ℤ) - M - 1) * x + Int.fib ((i : ℤ) - M) * y

theorem centered_rec (M x y i : ℕ) :
    centered M x y (i+2) = centered M x y (i+1) + centered M x y i := by
  simp only [centered, Nat.cast_add, Nat.cast_ofNat]
  rw [show (i:ℤ)+2-M-1 = ((i:ℤ)-M-1)+2 by ring,
      show (i:ℤ)+2-M = ((i:ℤ)-M)+2 by ring,
      Int.fib_add_two, Int.fib_add_two]
  rw [show (i:ℤ)-M-1+1 = (i:ℤ)+1-M-1 by ring,
      show (i:ℤ)-M+1 = (i:ℤ)+1-M by ring]
  ring

@[simp] theorem centered_at (M x y : ℕ) : centered M x y M = x := by
  simp [centered, show Int.fib (-1) = 1 by decide]

@[simp] theorem centered_next (M x y : ℕ) : centered M x y (M+1) = y := by
  simp [centered,
    show (M:ℤ)+1-M = 1 by ring]

private theorem centered_plus (M x y t : ℕ) (ht : 0 < t) :
    centered M x y (M+t) = (Nat.fib (t-1):ℤ)*x + (Nat.fib t:ℤ)*y := by
  simp only [centered, Nat.cast_add]
  rw [show (M:ℤ)+t-M-1 = ((t-1:ℕ):ℤ) by omega,
      show (M:ℤ)+t-M = (t:ℤ) by ring, Int.fib_natCast, Int.fib_natCast]

private theorem centered_minus (M x y t : ℕ) (ht : t ≤ M) :
    centered M x y (M-t) = (-1:ℤ)^t*((Nat.fib (t+1):ℤ)*x-(Nat.fib t:ℤ)*y) := by
  simp only [centered]
  rw [show ((M-t:ℕ):ℤ)-M-1 = -((t+1:ℕ):ℤ) by omega,
      show ((M-t:ℕ):ℤ)-M = -(t:ℤ) by omega,
      Int.fib_neg_natCast, Int.fib_neg_natCast, show t+1+1=t+2 by omega, pow_add (-1:ℤ) t 2,
      pow_succ (-1:ℤ) t]
  norm_num
  ring

private theorem adjacent_constant (G : ℕ → ℤ) (hG : ∀ i, G (i+2)=G (i+1)+G i) (i : ℕ) :
    Int.gcd (G i) (G (i+1)) = Int.gcd (G 0) (G 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i.succ+1=i+2 by omega, hG, Int.gcd_self_add_right, Int.gcd_comm]
    exact ih

private theorem centered_init (M x y : ℕ) (hc : Nat.Coprime x y) :
    Int.gcd (centered M x y 0) (centered M x y 1) = 1 := by
  rw [← adjacent_constant _ (centered_rec M x y) M, centered_at, centered_next]
  simpa [Int.gcd] using hc

private theorem shift_add (G : ℕ → ℤ) (hG : ∀i, G (i+2)=G (i+1)+G i)
    (i t : ℕ) :
    G (i+t+1) = (Nat.fib t:ℤ)*G i + (Nat.fib (t+1):ℤ)*G (i+1) := by
  have H (t : ℕ) :
      G (i+t+1) = (Nat.fib t:ℤ)*G i+(Nat.fib (t+1):ℤ)*G (i+1) ∧
      G (i+t+2) = (Nat.fib (t+1):ℤ)*G i+(Nat.fib (t+2):ℤ)*G (i+1) := by
    induction t with
    | zero => simp [hG, Nat.fib_two]; ring
    | succ t ih =>
      constructor
      · exact ih.2
      · rcases ih with ⟨h1,h2⟩
        rw [show i+t.succ+2=(i+t+1)+2 by omega,hG, show i+t+1+1=i+t+2 by omega,h1,h2]
        rw [show t.succ+1=t+2 by omega, show t.succ+2=(t+1)+2 by omega,
          Nat.fib_add_two (n:=t+1), Nat.fib_add_two (n:=t)]
        push_cast
        ring
  exact (H t).1

private theorem shift_gcd_dvd_fib (G : ℕ → ℤ) (hG : ∀ i, G (i+2)=G (i+1)+G i)
    (hinit : Int.gcd (G 0) (G 1)=1) (i k : ℕ) (hk : 0<k) :
    Int.gcd (G i) (G (i+k)) ∣ Nat.fib k := by
  let d := Int.gcd (G i) (G (i+k))
  have hd0 : (d:ℤ) ∣ G i := Int.gcd_dvd_left _ _
  have hd1 : (d:ℤ) ∣ G (i+k) := Int.gcd_dvd_right _ _
  have hform := shift_add G hG i (k-1)
  rw [show i+(k-1)+1=i+k by omega, show k-1+1=k by omega] at hform
  have hds : (d:ℤ) ∣ ((Nat.fib k:ℤ)*G (i+1)) := by
    convert dvd_sub hd1 (hd0.mul_left (Nat.fib (k-1):ℤ)) using 1
    rw [hform]; ring
  have hcop : IsCoprime (G i) (G (i+1)) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [adjacent_constant G hG i, hinit]
  have hdc : IsCoprime (d:ℤ) (G (i+1)) := hcop.of_isCoprime_of_dvd_left hd0
  have hh : (d:ℤ) ∣ (Nat.fib k:ℤ) := hdc.dvd_of_dvd_mul_right hds
  exact_mod_cast hh

/-- For distinct primes q,p, q cannot divide p to any natural power. -/
private theorem not_dvd_pow_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (e : ℕ) : ¬ q ∣ p^e := by
  intro hd
  exact hne ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd)).symm

/-- The non-p prime factors of a positive integer divide its p-free part. -/
private theorem dvd_pfree {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ N) : q ∣ N / p^N.factorization p := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self N p
  have hd' : q ∣ p^N.factorization p * (N / p^N.factorization p) := by rwa [hmul]
  exact (hq.dvd_mul.mp hd').resolve_left (not_dvd_pow_other hp hq hne _)

/-- Arithmetic part of the structural witness. Starting with x=p^T and
the p-free part y of F_(2t), the gcd of the two opposite endpoints of a
centred stride-t sequence has no prime divisor other than p. -/
theorem centered_endpoint_prime_support (M t T p : ℕ) (ht : 0<t) (hM : t≤M)
    (hp : p.Prime) :
    let N := Nat.fib (2*t)
    let x := p^T
    let y := N / p^N.factorization p
    ∀ q : ℕ, q.Prime →
      q ∣ Int.gcd (centered M x y (M+t)) (centered M x y (M-t)) → q=p := by
  dsimp only
  let N := Nat.fib (2*t)
  let x := p^T
  let y := N / p^N.factorization p
  let G := centered M x y
  have hN : N ≠ 0 := (Nat.fib_pos.mpr (by omega : 0 < 2*t)).ne'
  have hy : ¬p ∣ y := Nat.not_dvd_ordCompl hp hN
  have hxy : Nat.Coprime x y := ((hp.coprime_iff_not_dvd).mpr hy).pow_left T
  have hinit := centered_init M x y hxy
  have hD : Int.gcd (G (M+t)) (G (M-t)) ∣ N := by
    rw [Int.gcd_comm, show M+t = M-t+(2*t) by omega]
    exact shift_gcd_dvd_fib G (centered_rec M x y) hinit (M-t) (2*t) (by omega)
  intro q hq hqd
  change q ∣ Int.gcd (G (M+t)) (G (M-t)) at hqd
  by_contra hne
  have hn := not_dvd_pow_other hp hq hne T
  have hqy : q ∣ y := dvd_pfree hp hq hne (dvd_trans hqd hD)
  have hc : IsCoprime (q:ℤ) (x:ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using hq.coprime_iff_not_dvd.mpr hn
  have hqyi : (q:ℤ) ∣ (y:ℤ) := by exact_mod_cast hqy
  have hqplus : (q:ℤ) ∣ G (M+t) := (Int.dvd_gcd_iff.mp hqd).1
  have hqminus : (q:ℤ) ∣ G (M-t) := (Int.dvd_gcd_iff.mp hqd).2
  rw [show G (M+t) = _ by exact centered_plus M x y t ht] at hqplus
  rw [show G (M-t) = _ by exact centered_minus M x y t hM] at hqminus
  have hA : (q:ℤ) ∣ (Nat.fib (t-1):ℤ)*x := by
    convert dvd_sub hqplus (hqyi.mul_left (Nat.fib t:ℤ)) using 1; ring
  have hsign : (-1:ℤ)^t * ((-1:ℤ)^t * ((Nat.fib (t+1):ℤ)*x-(Nat.fib t:ℤ)*y)) =
      (Nat.fib (t+1):ℤ)*x-(Nat.fib t:ℤ)*y := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hb' : (q:ℤ) ∣ (Nat.fib (t+1):ℤ)*x-(Nat.fib t:ℤ)*y := by
    rw [← hsign]; exact hqminus.mul_left _
  have hB : (q:ℤ) ∣ (Nat.fib (t+1):ℤ)*x := by
    convert dvd_add hb' (hqyi.mul_left (Nat.fib t:ℤ)) using 1; ring
  have hfa : q ∣ Nat.fib (t-1) := by exact_mod_cast hc.dvd_of_dvd_mul_right hA
  have hfb : q ∣ Nat.fib (t+1) := by exact_mod_cast hc.dvd_of_dvd_mul_right hB
  have hcop : Nat.Coprime (Nat.fib (t-1)) (Nat.fib (t+1)) := by
    rw [show t+1=(t-1)+2 by omega, Nat.fib_add_two, Nat.coprime_self_add_right]
    exact Nat.fib_coprime_fib_succ _
  have hdiv := Nat.dvd_gcd hfa hfb
  change Nat.gcd (Nat.fib (t-1)) (Nat.fib (t+1)) = 1 at hcop
  rw [hcop] at hdiv
  exact hq.ne_one (Nat.dvd_one.mp hdiv)

/-- A single endpoint modulus, required to work even on primitive
initial pairs. This restricted model suffices to refute the universal claim. -/
def validEndpointModulus (s Q : ℕ) : Prop :=
  ∀ (G : ℕ → ℤ), (∀ i, G (i+2)=G (i+1)+G i) →
    Int.gcd (G 0) (G 1)=1 → ∀ m n : ℕ,
    ((¬ Q ∣ Int.gcd (G m) (G (n+s+s))) ∧
     (¬ Q ∣ Int.gcd (G (m+s+s)) (G n))) ↔
      gcd3 (G (m+s)*G n) (G m*G (n+s+s)) (G (m+s+s)*G (n+s)) =
      gcd3 (G m*G (n+s)) (G (m+s+s)*G n) (G (m+s)*G (n+s+s))

/-- If x has p-adic exponent v_p(F)+v_p(L)+1, division by a
common divisor of F and x leaves exponent at least v_p(L)+1. -/
private theorem excessive_after_division {p F L d : ℕ} (hp : p.Prime)
    (hF : F≠0) (hdF : d∣F)
    (hdx : d∣p^(F.factorization p+L.factorization p+1)) :
    p^(L.factorization p+1) ∣ p^(F.factorization p+L.factorization p+1)/d := by
  let T := F.factorization p+L.factorization p+1
  have hd0 : d ≠ 0 := by intro h; subst d; exact hF (by simpa using hdF)
  have hquo : p^T/d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (pow_pos hp.pos T) hdx) (Nat.pos_of_ne_zero hd0)).ne'
  apply (hp.pow_dvd_iff_le_factorization hquo).mpr
  rw [Nat.factorization_div hdx, Finsupp.tsub_apply, Nat.factorization_pow_self hp]
  have hle := (Nat.factorization_le_iff_dvd hd0 hF).mpr hdF p
  omega

/-- Assuming one universal endpoint modulus works, all its prime factors
must equal each chosen prime divisor of the stride Lucas number. -/
theorem valid_endpoint_forces_prime_support (s Q p : ℕ) (hs : 0<s)
    (hp : p.Prime) (hpL : p ∣ (lucas s).natAbs)
    (hvalid : validEndpointModulus s Q) :
    ∀ q : ℕ, q.Prime → q∣Q → q=p := by
  let F := Nat.fib s
  let L := (lucas s).natAbs
  let T := F.factorization p+L.factorization p+1
  let M := 2*s
  let N := Nat.fib (2*M)
  let x := p^T
  let y := N / p^N.factorization p
  let G := centered M x y
  have hF : F≠0 := (Nat.fib_pos.mpr hs).ne'
  have hN : N≠0 := (Nat.fib_pos.mpr (by dsimp [M]; omega : 0<2*M)).ne'
  have hxy : Nat.Coprime x y :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hN)).pow_left T
  have hinit := centered_init M x y hxy
  have hg : ∀ i, G (i+2)=G (i+1)+G i := centered_rec M x y
  have hinit' : G 0 ≠ 0 ∨ G 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    change Int.gcd (G 0) (G 1) = 1 at hinit
    rw [hboth.1,hboth.2] at hinit
    contradiction
  let dx := Int.gcd (G M) (G (M+s))
  let dy := Int.gcd (G M) (G s)
  have hc : G M = (x:ℤ) := centered_at M x y
  have hdxF : dx∣F := shift_gcd_dvd_fib G hg hinit M s hs
  have hdyF : dy∣F := by
    change Int.gcd (G M) (G s) ∣ F
    rw [Int.gcd_comm, show M=s+s by dsimp [M]; omega]
    exact shift_gcd_dvd_fib G hg hinit s s hs
  have hdxX : dx∣x := by
    have hh : (dx:ℤ) ∣ G M := Int.gcd_dvd_left _ _
    rw [hc] at hh
    exact_mod_cast hh
  have hdyX : dy∣x := by
    have hh : (dy:ℤ) ∣ G M := Int.gcd_dvd_left _ _
    rw [hc] at hh
    exact_mod_cast hh
  have hdxP : ((p^(L.factorization p+1):ℕ):ℤ) ∣ G M/(dx:ℤ) := by
    rw [hc]
    exact_mod_cast excessive_after_division hp hF hdxF hdxX
  have hdyP : ((p^(L.factorization p+1):ℕ):ℤ) ∣ G M/(dy:ℤ) := by
    rw [hc]
    exact_mod_cast excessive_after_division hp hF hdyF hdyX
  have hneq :
      gcd3 (G (M+s)*G 0) (G M*G (0+s+s)) (G (M+s+s)*G (0+s)) ≠
      gcd3 (G M*G (0+s)) (G (M+s+s)*G 0) (G (M+s)*G (0+s+s)) := by
    intro he
    have hprime := ((sequence_equal_iff_prime_exclusions G hg hinit' M 0 s hs).mp he p hp hpL).1
    rw [show 0+s+s=M by dsimp [M];omega, zero_add] at hprime
    rcases hprime with hx | hy
    · exact hx hdxP
    · exact hy hdyP
  have hQ : Q∣x ∨ Q∣Int.gcd (G (M+M)) (G (M-M)) := by
    by_contra hn
    push Not at hn
    apply hneq
    apply (hvalid G hg hinit M 0).mp
    rw [show 0+s+s=M by dsimp [M];omega, hc,Int.gcd_self, Int.natAbs_natCast,
      show M+s+s=M+M by dsimp [M];omega]
    simpa only [Nat.sub_self] using hn
  intro q hq hqd
  rcases hQ with hqx | hqg
  · have hh := hq.dvd_of_dvd_pow (dvd_trans hqd hqx)
    exact ((hp.dvd_iff_eq hq.ne_one).mp hh).symm
  · exact centered_endpoint_prime_support M M T p (by dsimp [M];omega) (le_refl M) hp q hq
      (dvd_trans hqd hqg)

private theorem valid_endpoint_ne_one (s Q : ℕ) (h : validEndpointModulus s Q) : Q≠1 := by
  intro hQ
  subst Q
  let G := centered 0 1 1
  have hG := centered_rec 0 1 1
  have hinit := centered_init 0 1 1 (by decide)
  have he : gcd3 (G (0+s)*G 0) (G 0*G (0+s+s)) (G (0+s+s)*G (0+s)) =
      gcd3 (G 0*G (0+s)) (G (0+s+s)*G 0) (G (0+s)*G (0+s+s)) := by
    rw [mul_comm (G (0+s)) (G 0), mul_comm (G 0) (G (0+s+s)),
        mul_comm (G (0+s+s)) (G (0+s))]
  exact ((h G hG hinit 0 0).mpr he).1 (one_dvd _)

/-- If two distinct primes divide the relevant Lucas number, no single
positive endpoint modulus works, even for coprime initial pairs. -/
theorem no_endpoint_modulus_of_two_primes (s p q : ℕ) (hs : 0<s)
    (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (hpL : p∣(lucas s).natAbs) (hqL : q∣(lucas s).natAbs) :
    ¬ ∃ Q : ℕ, 0<Q ∧ validEndpointModulus s Q := by
  rintro ⟨Q,hQ,hvalid⟩
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (valid_endpoint_ne_one s Q hvalid)
  exact hne ((valid_endpoint_forces_prime_support s Q p hs hp hpL hvalid r hr hrQ).symm.trans
      (valid_endpoint_forces_prime_support s Q q hs hq hqL hvalid r hr hrQ))

/-- The two stride gcd descriptions for primitive initial terms. -/
theorem stride_gcd_eq_fib (G : ℕ → ℤ) (hG : ∀ i, G (i+2)=G (i+1)+G i)
    (hinit : Int.gcd (G 0) (G 1)=1) (i k : ℕ) (hk : 0<k) :
    Int.gcd (G i) (G (i+k)) = Int.gcd (G i) (Nat.fib k:ℤ) ∧
    Int.gcd (G i) (G (i+k)) = Int.gcd (G (i+k)) (Nat.fib k:ℤ) := by
  let d := Int.gcd (G i) (G (i+k))
  have hdF : (d:ℤ) ∣ (Nat.fib k:ℤ) := by
    exact_mod_cast shift_gcd_dvd_fib G hG hinit i k hk
  have hd0 : (d:ℤ) ∣ G i := Int.gcd_dvd_left _ _
  have hd1 : (d:ℤ) ∣ G (i+k) := Int.gcd_dvd_right _ _
  have hform := shift_add G hG i (k-1)
  rw [show i+(k-1)+1=i+k by omega, show k-1+1=k by omega] at hform
  constructor
  · apply Nat.dvd_antisymm (Int.dvd_gcd hd0 hdF)
    let e := Int.gcd (G i) (Nat.fib k:ℤ)
    have he0 : (e:ℤ) ∣ G i := Int.gcd_dvd_left _ _
    have heF : (e:ℤ) ∣ (Nat.fib k:ℤ) := Int.gcd_dvd_right _ _
    have he1 : (e:ℤ) ∣ G (i+k) := by
      rw [hform]
      exact dvd_add (he0.mul_left _) (heF.mul_right _)
    exact Int.dvd_gcd he0 he1
  · apply Nat.dvd_antisymm (Int.dvd_gcd hd1 hdF)
    let e := Int.gcd (G (i+k)) (Nat.fib k:ℤ)
    have he1 : (e:ℤ) ∣ G (i+k) := Int.gcd_dvd_left _ _
    have heF : (e:ℤ) ∣ (Nat.fib k:ℤ) := Int.gcd_dvd_right _ _
    have heprod : (e:ℤ) ∣ (Nat.fib (k-1):ℤ)*G i := by
      convert dvd_sub he1 (heF.mul_right (G (i+1))) using 1
      rw [hform]; ring
    have hFcop : IsCoprime (Nat.fib k:ℤ) (Nat.fib (k-1):ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simp only [Int.natAbs_natCast]
      rw [show Nat.fib k = Nat.fib (k-1+1) by congr 1; omega]
      exact (Nat.fib_coprime_fib_succ _).symm
    have hecop := hFcop.of_isCoprime_of_dvd_left heF
    have he0 := hecop.dvd_of_dvd_mul_left heprod
    exact Int.dvd_gcd he0 he1

/-- Removing gcd(a,F) shifts the prime threshold by v_p(F). -/
theorem quotient_threshold (a : ℤ) (F p e : ℕ) (hF : F≠0) (hp : p.Prime) :
    (((p^(e+1):ℕ):ℤ) ∣ a/(Int.gcd a (F:ℤ):ℤ)) ↔
      (((p^(F.factorization p+e+1):ℕ):ℤ) ∣ a) := by
  by_cases ha : a=0
  · simp [ha]
  have hA : a.natAbs≠0 := by simpa using ha
  let d := Nat.gcd a.natAbs F
  have hd : d∣a.natAbs := Nat.gcd_dvd_left _ _
  have hdiv0 : a.natAbs/d≠0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hd)
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))).ne'
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left _ _)]
  change p^(e+1) ∣ a.natAbs/d ↔ p^(F.factorization p+e+1) ∣ a.natAbs
  rw [hp.pow_dvd_iff_le_factorization hdiv0, hp.pow_dvd_iff_le_factorization hA,
    Nat.factorization_div hd, Finsupp.tsub_apply]
  dsimp [d]
  rw [Nat.factorization_gcd hA hF, Finsupp.inf_apply]
  omega

/-- Prime-power Lucas numbers admit a universal endpoint modulus for
primitive integer Fibonacci sequences. -/
theorem endpoint_modulus_of_prime_power (s p e : ℕ) (hs : 0<s)
    (hp : p.Prime) (he : 0<e) (hL : (lucas s).natAbs=p^e) :
    validEndpointModulus s (p^((Nat.fib s).factorization p+e+1)) := by
  intro G hG hinit m n
  let a := G m
  let c := G (m+s+s)
  let u := G (n+s+s)
  let w := G n
  let dx := Int.gcd a (G (m+s))
  let dy := Int.gcd u (G (n+s))
  let F := Nat.fib s
  have hF : F≠0 := (Nat.fib_pos.mpr hs).ne'
  have hinit' : G 0 ≠ 0 ∨ G 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [hn.1,hn.2] at hinit
    contradiction
  have hcrit := sequence_equal_iff_prime_exclusions G hG hinit' m n s hs
  dsimp only at hcrit
  have hdx1 : dx=Int.gcd a (F:ℤ) := (stride_gcd_eq_fib G hG hinit m s hs).1
  have hdx2 : dx=Int.gcd c (F:ℤ) := by
    change Int.gcd (G m) (G (m+s)) = _
    rw [stride_adjacent_gcd G hG m s]
    exact (stride_gcd_eq_fib G hG hinit (m+s) s hs).2
  have hdy1 : dy=Int.gcd u (F:ℤ) := by
    change Int.gcd (G (n+s+s)) (G (n+s))=_
    rw [Int.gcd_comm]
    exact (stride_gcd_eq_fib G hG hinit (n+s) s hs).2
  have hdy2 : dy=Int.gcd w (F:ℤ) := by
    change Int.gcd (G (n+s+s)) (G (n+s))=_
    rw [Int.gcd_comm, ← stride_adjacent_gcd G hG n s]
    exact (stride_gcd_eq_fib G hG hinit n s hs).1
  have ha := quotient_threshold a F p e hF hp
  have hc := quotient_threshold c F p e hF hp
  have hu := quotient_threshold u F p e hF hp
  have hw := quotient_threshold w F p e hF hp
  rw [← hdx1] at ha
  rw [← hdx2] at hc
  rw [← hdy1] at hu
  rw [← hdy2] at hw
  rw [hcrit]
  change ((¬ p^(F.factorization p+e+1) ∣ Int.gcd a u) ∧
      (¬ p^(F.factorization p+e+1) ∣ Int.gcd c w)) ↔
      ∀ q : ℕ, q.Prime → q∣(lucas s).natAbs →
      ((¬ ((q^((lucas s).natAbs.factorization q+1):ℕ):ℤ) ∣ a/(dx:ℤ) ∨
        ¬ ((q^((lucas s).natAbs.factorization q+1):ℕ):ℤ) ∣ u/(dy:ℤ)) ∧
       (¬ ((q^((lucas s).natAbs.factorization q+1):ℕ):ℤ) ∣ c/(dx:ℤ) ∨
        ¬ ((q^((lucas s).natAbs.factorization q+1):ℕ):ℤ) ∣ w/(dy:ℤ)))
  simp only [Int.dvd_gcd_iff, not_and_or]
  rw [hL]
  have hpp : p∣p^e := dvd_pow_self p he.ne'
  constructor
  · intro h q hq hqd
    have hqp : q=p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd)).symm
    subst q
    rw [Nat.factorization_pow_self hp,ha,hu,hc,hw]
    exact h
  · intro h
    specialize h p hp hpp
    rw [Nat.factorization_pow_self hp,ha,hu,hc,hw] at h
    exact h

private theorem lucas_fib_shift (t : ℕ) :
    lucas (t+1) = ((2*Nat.fib t+Nat.fib (t+1):ℕ):ℤ) := by
  have H (t : ℕ) :
      lucas (t+1) = ((2*Nat.fib t+Nat.fib (t+1):ℕ):ℤ) ∧
      lucas (t+2) = ((2*Nat.fib (t+1)+Nat.fib (t+2):ℕ):ℤ) := by
    induction t with
    | zero => norm_num [lucas,coeff]
    | succ t ih =>
      constructor
      · exact ih.2
      · rw [show t.succ+2=(t+1)+2 by omega, lucas_succ_succ (t+1), ih.2, ih.1,
          show t+1+1=t+2 by omega, Nat.fib_add_two (n:=t+1), Nat.fib_add_two (n:=t)]
        push_cast
        ring
  exact (H t).1

/-- The classical doubling identity, for the Lucas recurrence used here. -/
theorem fib_double_lucas (s : ℕ) (hs : 0<s) :
    Nat.fib (2*s) = Nat.fib s * (lucas s).natAbs := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show 2*t.succ=2*t+2 by omega, Nat.fib_two_mul_add_two, show t.succ=t+1 by rfl,
    lucas_fib_shift]
  simp only [Int.natAbs_natCast]

/-- The endpoint criterion in terms of primitive seeds, using exactly the
modulus Q_p=p^(v_p(F_(2s))+1) for each prime p dividing L_s. -/
theorem sequence_endpoint_criterion_primitive (G : ℕ → ℤ)
    (hG : ∀ i, G (i+2)=G (i+1)+G i) (hinit : Int.gcd (G 0) (G 1)=1)
    (m n s : ℕ) (hs : 0<s) :
    gcd3 (G (m+s)*G n) (G m*G (n+s+s)) (G (m+s+s)*G (n+s)) =
      gcd3 (G m*G (n+s)) (G (m+s+s)*G n) (G (m+s)*G (n+s+s)) ↔
      ∀ p : ℕ, p.Prime → p∣(lucas s).natAbs →
        (¬ p^((Nat.fib (2*s)).factorization p+1) ∣ Int.gcd (G m) (G (n+s+s))) ∧
        (¬ p^((Nat.fib (2*s)).factorization p+1) ∣ Int.gcd (G (m+s+s)) (G n)) := by
  let a := G m
  let c := G (m+s+s)
  let u := G (n+s+s)
  let w := G n
  let dx := Int.gcd a (G (m+s))
  let dy := Int.gcd u (G (n+s))
  let F := Nat.fib s
  let L := (lucas s).natAbs
  have hF : F≠0 := (Nat.fib_pos.mpr hs).ne'
  have hL : L≠0 := by
    intro hz
    have hh := fib_double_lucas s hs
    change Nat.fib (2*s)=F*L at hh
    rw [hz,mul_zero] at hh
    exact (Nat.fib_pos.mpr (by omega : 0<2*s)).ne' hh
  have hinit' : G 0 ≠ 0 ∨ G 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [hn.1,hn.2] at hinit
    contradiction
  have hdx1 : dx=Int.gcd a (F:ℤ) := (stride_gcd_eq_fib G hG hinit m s hs).1
  have hdx2 : dx=Int.gcd c (F:ℤ) := by
    change Int.gcd (G m) (G (m+s)) = _
    rw [stride_adjacent_gcd G hG m s]
    exact (stride_gcd_eq_fib G hG hinit (m+s) s hs).2
  have hdy1 : dy=Int.gcd u (F:ℤ) := by
    change Int.gcd (G (n+s+s)) (G (n+s))=_
    rw [Int.gcd_comm]
    exact (stride_gcd_eq_fib G hG hinit (n+s) s hs).2
  have hdy2 : dy=Int.gcd w (F:ℤ) := by
    change Int.gcd (G (n+s+s)) (G (n+s))=_
    rw [Int.gcd_comm, ← stride_adjacent_gcd G hG n s]
    exact (stride_gcd_eq_fib G hG hinit n s hs).1
  have hcrit := sequence_equal_iff_prime_exclusions G hG hinit' m n s hs
  dsimp only at hcrit
  rw [hcrit]
  change (∀ p : ℕ, p.Prime → p∣L →
      ((¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ a/(dx:ℤ) ∨
        ¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ u/(dy:ℤ)) ∧
       (¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ c/(dx:ℤ) ∨
        ¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ w/(dy:ℤ)))) ↔
    ∀ p : ℕ, p.Prime → p∣L →
      (¬ p^((Nat.fib (2*s)).factorization p+1) ∣ Int.gcd a u) ∧
      (¬ p^((Nat.fib (2*s)).factorization p+1) ∣ Int.gcd c w)
  rw [fib_double_lucas s hs, Nat.factorization_mul hF hL]
  simp only [Finsupp.add_apply, Int.dvd_gcd_iff, not_and_or]
  have hiff (p : ℕ) (hp : p.Prime) :
      (((¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ a/(dx:ℤ) ∨
        ¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ u/(dy:ℤ)) ∧
       (¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ c/(dx:ℤ) ∨
        ¬ ((p^(L.factorization p+1):ℕ):ℤ) ∣ w/(dy:ℤ)))) ↔
      (((¬ ((p^(F.factorization p+L.factorization p+1):ℕ):ℤ) ∣ a ∨
        ¬ ((p^(F.factorization p+L.factorization p+1):ℕ):ℤ) ∣ u) ∧
       (¬ ((p^(F.factorization p+L.factorization p+1):ℕ):ℤ) ∣ c ∨
        ¬ ((p^(F.factorization p+L.factorization p+1):ℕ):ℤ) ∣ w))) := by
    have ha := quotient_threshold a F p (L.factorization p) hF hp
    have hc := quotient_threshold c F p (L.factorization p) hF hp
    have hu := quotient_threshold u F p (L.factorization p) hF hp
    have hw := quotient_threshold w F p (L.factorization p) hF hp
    rw [← hdx1] at ha
    rw [← hdx2] at hc
    rw [← hdy1] at hu
    rw [← hdy2] at hw
    rw [ha,hc,hu,hw]
  exact ⟨fun h p hp hd => (hiff p hp).mp (h p hp hd),
    fun h p hp hd => (hiff p hp).mpr (h p hp hd)⟩

#print axioms Hosoya.sequence_endpoint_criterion_primitive

/-- In the prime-power case the modulus from the article can be expressed
using the single Fibonacci number F_(2s). -/
theorem endpoint_modulus_fib_double (s p e : ℕ) (hs : 0<s)
    (hp : p.Prime) (he : 0<e) (hL : (lucas s).natAbs=p^e) :
    validEndpointModulus s (p^((Nat.fib (2*s)).factorization p+1)) := by
  rw [fib_double_lucas s hs, hL,
    Nat.factorization_mul (Nat.fib_pos.mpr hs).ne' (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply,Nat.factorization_pow_self hp]
  exact endpoint_modulus_of_prime_power s p e hs hp he hL

/-- Complete classification for the endpoint-only interpretation, with
primitive initial seeds (equivalently, all seeds after global normalisation). -/
theorem endpoint_single_modulus_iff_prime_power (s : ℕ) (hs : 2≤s) :
    (∃ Q : ℕ, 0<Q ∧ validEndpointModulus s Q) ↔
      ∃ p e : ℕ, p.Prime ∧ 0<e ∧ (lucas s).natAbs=p^e := by
  have hspos : 0<s := by omega
  let L := (lucas s).natAbs
  have hLval : L=2*Nat.fib (s-1)+Nat.fib s := by
    dsimp [L]
    rw [show s=s-1+1 by omega, lucas_fib_shift, Int.natAbs_natCast]
    congr 1
  have hLgt : 1<L := by
    rw [hLval]
    have h1 := Nat.fib_pos.mpr (show 0<s-1 by omega)
    have h2 := Nat.fib_pos.mpr hspos
    omega
  constructor
  · rintro ⟨Q,hQ,hvalid⟩
    obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (valid_endpoint_ne_one s Q hvalid)
    obtain ⟨p,hp,hpL⟩ := Nat.exists_prime_and_dvd (show L≠1 by omega)
    have hrp := valid_endpoint_forces_prime_support s Q p hspos hp hpL hvalid r hr hrQ
    have hrL : r∣L := by rwa [hrp]
    have hfact : L.factorization = Finsupp.single r (L.factorization r) := by
      ext q
      by_cases hqr : q=r
      · subst q; simp
      · rw [Finsupp.single_eq_of_ne hqr]
        by_contra hn
        have hqp : q.Prime := by
          by_contra hnp
          exact hn (Nat.factorization_eq_zero_of_not_prime _ hnp)
        have hqL : q∣L := Nat.dvd_of_factorization_pos hn
        exact hqr (valid_endpoint_forces_prime_support s Q q hspos hqp hqL hvalid r hr hrQ).symm
    exact ⟨r,L.factorization r,hr,
      hr.factorization_pos_of_dvd (by omega) hrL,
      Nat.eq_pow_of_factorization_eq_single (by omega) hfact⟩
  · rintro ⟨p,e,hp,he,hL⟩
    exact ⟨p^((Nat.fib s).factorization p+e+1),pow_pos hp.pos _,
      endpoint_modulus_of_prime_power s p e hspos hp he hL⟩

#print axioms Hosoya.endpoint_single_modulus_iff_prime_power
#print axioms Hosoya.endpoint_modulus_fib_double
#print axioms Hosoya.endpoint_modulus_of_prime_power
#print axioms Hosoya.centered_endpoint_prime_support
#print axioms Hosoya.no_endpoint_modulus_of_two_primes

end Hosoya
