module

public import problems.hosoya_star_gcd.lean.GCDCore
public import problems.hosoya_star_gcd.lean.Stride

@[expose] public section

namespace Hosoya

/-! Indices are zero-based. The first coordinates m and n below denote
respectively the least x and the least y index, i.e. the opposite indexing
from the decreasing y triple in the paper. -/
theorem sequence_triangles (G : ℕ → ℤ) (hG : ∀ i, G (i+2) = G (i+1) + G i)
    (hinit : G 0 ≠ 0 ∨ G 1 ≠ 0) (m n s : ℕ) (hs : 0 < s) :
    let x0 := G m
    let x1 := G (m+s)
    let x2 := G (m+s+s)
    let y0 := G (n+s+s)
    let y1 := G (n+s)
    let y2 := G n
    let dx := Int.gcd x0 x1
    let dy := Int.gcd y0 y1
    let A := gcd3 (x1*y2) (x0*y0) (x2*y1)
    let B := gcd3 (x0*y1) (x2*y2) (x1*y0)
    A = dx*dy*gcd3 (x2/(dx : ℤ)) (y2/(dy : ℤ)) (lucas s ^ 2) ∧
    B = dx*dy*gcd3 (x0/(dx : ℤ)) (y0/(dy : ℤ)) (lucas s ^ 2) ∧
    Nat.gcd A B = dx*dy*gcd3 (x0/(dx : ℤ)) (y0/(dy : ℤ)) (lucas s) := by
  dsimp only
  let E : ℤ := (-1)^s
  have hE : E*E = 1 := by
    change (-1 : ℤ)^s * (-1 : ℤ)^s = 1
    rw [← mul_pow]
    norm_num
  have hnE : (-E)*(-E) = 1 := by rw [neg_mul_neg,hE]
  have hxs : G (m+s+s) = lucas s * G (m+s) - E * G m := stride_identity G hG m s
  have hys : G (n+s+s) = lucas s * G (n+s) - E * G n := stride_identity G hG n s
  have hxrel : G m = E * lucas s * G (m+s) + (-E) * G (m+s+s) := by
    rw [hxs]
    calc
      G m = E*E*G m := by rw [hE,one_mul]
      _ = _ := by ring
  have hyrel : G (n+s+s) = 1 * lucas s * G (n+s) + (-E) * G n := by
    rw [hys]; ring
  have hxpos := stride_gcd_pos G hG hinit m s hs
  have hypos : 0 < Int.gcd (G (n+s+s)) (G (n+s)) := by
    rw [Int.gcd_comm]
    exact stride_gcd_pos G hG hinit (n+s) s hs
  exact original_triangles hxpos hypos hE hnE (by norm_num : (1:ℤ)*1=1) hnE hxrel hyrel

end Hosoya
#print axioms Hosoya.sequence_triangles
