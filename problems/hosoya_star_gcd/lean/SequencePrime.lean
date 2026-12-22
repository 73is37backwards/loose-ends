module

public import problems.hosoya_star_gcd.lean.Sequence
public import problems.hosoya_star_gcd.lean.PrimeCriterion

@[expose] public section

namespace Hosoya

theorem stride_adjacent_gcd (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (m s : ℕ) :
    Int.gcd (G m) (G (m+s)) = Int.gcd (G (m+s)) (G (m+s+s)) := by
  have hnE : (-((-1:ℤ)^s))*(-((-1:ℤ)^s))=1 := by rw [neg_mul_neg, ← mul_pow]; norm_num
  have hrel : G (m+s+s) = 1*lucas s*G (m+s) + (-((-1:ℤ)^s))*G m := by
    rw [stride_identity G hG m s]; ring
  have he := adjacent_gcd_equal hnE hrel
  rw [Int.gcd_comm (G (m+s+s)), Int.gcd_comm (G (m+s)) (G m)] at he
  exact he.symm

private theorem lucas_pos (s : ℕ) : 0 < lucas s := by
  have H (s : ℕ) : 0 < lucas s ∧ 0 < lucas (s+1) := by
    induction s with
    | zero => norm_num [lucas_zero, lucas_one]
    | succ s ih =>
      constructor
      · exact ih.2
      · rw [show s.succ+1=s+2 by omega, lucas_succ_succ]
        exact add_pos ih.2 ih.1
  exact (H s).1

/-- The prime-by-prime equality criterion for arbitrary nonzero generalized
Fibonacci sequences and every positive stride. Indices m,n are the least
indices of the two stride triples; the second triple runs in reverse. -/
theorem sequence_equal_iff_prime_exclusions (G : ℕ → ℤ)
    (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (hinit : G 0 ≠ 0 ∨ G 1 ≠ 0) (m n s : ℕ) (hs : 0 < s) :
    let a := G m
    let b := G (m+s)
    let c := G (m+s+s)
    let u := G (n+s+s)
    let v := G (n+s)
    let w := G n
    let dx := Int.gcd a b
    let dy := Int.gcd u v
    let L := lucas s
    gcd3 (b*w) (a*u) (c*v) = gcd3 (a*v) (c*w) (b*u) ↔
      ∀ p : ℕ, p.Prime → p ∣ L.natAbs →
        ((¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ a/(dx:ℤ) ∨
          ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ u/(dy:ℤ)) ∧
         (¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ c/(dx:ℤ) ∨
          ¬ ((p^(L.natAbs.factorization p+1) : ℕ):ℤ) ∣ w/(dy:ℤ))) := by
  dsimp only
  let a := G m
  let b := G (m+s)
  let c := G (m+s+s)
  let u := G (n+s+s)
  let v := G (n+s)
  let w := G n
  let dx := Int.gcd a b
  let dy := Int.gcd u v
  let L := lucas s
  let A := gcd3 (b*w) (a*u) (c*v)
  let B := gcd3 (a*v) (c*w) (b*u)
  let gA := gcd3 (c/(dx:ℤ)) (w/(dy:ℤ)) (L^2)
  let gB := gcd3 (a/(dx:ℤ)) (u/(dy:ℤ)) (L^2)
  let gC := gcd3 (a/(dx:ℤ)) (u/(dy:ℤ)) L
  let gD := gcd3 (c/(dx:ℤ)) (w/(dy:ℤ)) L
  change A = B ↔ _
  have hxpos : 0 < dx := stride_gcd_pos G hG hinit m s hs
  have hypos : 0 < dy := by
    change 0 < Int.gcd u v
    rw [Int.gcd_comm]
    exact stride_gcd_pos G hG hinit (n+s) s hs
  have hpos : 0 < dx*dy := Nat.mul_pos hxpos hypos
  have hform := sequence_triangles G hG hinit m n s hs
  change A=dx*dy*gA ∧ B=dx*dy*gB ∧ Nat.gcd A B=dx*dy*gC at hform
  rcases hform with ⟨hA,hB,hC⟩
  have hcommon : Nat.gcd gA gB = gC := by
    rw [hA,hB,Nat.gcd_mul_left] at hC
    exact Nat.eq_of_mul_eq_mul_left hpos hC
  have hdx : Int.gcd c b = dx := by
    change Int.gcd (G (m+s+s)) (G (m+s)) = _
    rw [Int.gcd_comm, ← stride_adjacent_gcd G hG m s]
  have hdy : Int.gcd w v = dy := by
    change Int.gcd (G n) (G (n+s)) = _
    rw [stride_adjacent_gcd G hG n s, Int.gcd_comm]
  have hswap := (sequence_triangles G hG hinit n m s hs).2.2
  change Nat.gcd (gcd3 (v*a) (w*c) (u*b)) (gcd3 (w*b) (u*a) (v*c)) =
    Int.gcd w v * Int.gcd c b * gcd3 (w/(Int.gcd w v:ℤ)) (c/(Int.gcd c b:ℤ)) L at hswap
  rw [hdx,hdy,mul_comm v a,mul_comm w c,mul_comm u b,
    mul_comm w b,mul_comm u a,mul_comm v c] at hswap
  have hswap' : Nat.gcd B A = dx*dy*gD := by
    have hg : gcd3 (w/(dy:ℤ)) (c/(dx:ℤ)) L = gD := by
      unfold gD gcd3
      rw [Int.gcd_comm (w/(dy:ℤ))]
    rw [hg,mul_comm dy dx] at hswap
    exact hswap
  rw [Nat.gcd_comm B A,hC] at hswap'
  have hcommon' : gC = gD := Nat.eq_of_mul_eq_mul_left hpos hswap'
  have he : A = B ↔ gA = gB := by
    rw [hA,hB,Nat.mul_left_cancel_iff hpos]
  rw [he]
  exact normalized_prime_criterion (a/(dx:ℤ)) (c/(dx:ℤ)) (u/(dy:ℤ)) (w/(dy:ℤ)) L
    (ne_of_gt (lucas_pos s)) hcommon hcommon'

#print axioms Hosoya.sequence_equal_iff_prime_exclusions

end Hosoya
