module

public import problems.mary_partition_residues.lean.TwoAdicStateMatrix

@[expose] public section
namespace TwoAdicUnitKernel
open Matrix TwoAdicOrbit TwoAdicStateMatrix

theorem triangular_kernel (a b c d : ℤ)
    (ha : a%2=1) (hc : c%2=0) (hd : d%2=1) :
    ∀ k : ℕ, ∀ x y : ℤ,
      a*x+b*y ≡ 0 [ZMOD (2^k:ℤ)] →
      c*x+d*y ≡ 0 [ZMOD (2^k:ℤ)] →
      x ≡ 0 [ZMOD (2^k:ℤ)] ∧ y ≡ 0 [ZMOD (2^k:ℤ)] := by
  intro k
  induction k with
  | zero => intro x y _ _; simp [Int.ModEq]
  | succ k ih =>
    intro x y h1 h2
    have hdiv : (2:ℤ) ∣ 2^(k+1) := ⟨2^k,by rw [pow_succ]; ring⟩
    have h1' := h1.of_dvd hdiv
    have h2' := h2.of_dvd hdiv
    change (a*x+b*y)%2=0 at h1'
    change (c*x+d*y)%2=0 at h2'
    rw [mod_linear,hc,hd] at h2'
    have hy : y%2=0 := by omega
    rw [mod_linear,ha,hy] at h1'
    have hx : x%2=0 := by omega
    have hx' : x=2*(x/2) := by omega
    have hy' : y=2*(y/2) := by omega
    have hh1 : a*x+b*y = 2*(a*(x/2)+b*(y/2)) := by
      conv_lhs => rw [hx',hy']
      ring
    have hh2 : c*x+d*y = 2*(c*(x/2)+d*(y/2)) := by
      conv_lhs => rw [hx',hy']
      ring
    rw [hh1,show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring] at h1
    rw [hh2,show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring] at h2
    have hg1 : a*(x/2)+b*(y/2) ≡ 0 [ZMOD (2^k:ℤ)] :=
      Int.ModEq.mul_left_cancel' (by decide : (2:ℤ)≠0) (by simpa using h1)
    have hg2 : c*(x/2)+d*(y/2) ≡ 0 [ZMOD (2^k:ℤ)] :=
      Int.ModEq.mul_left_cancel' (by decide : (2:ℤ)≠0) (by simpa using h2)
    obtain ⟨hz,hw⟩ := ih _ _ hg1 hg2
    constructor
    · conv_lhs => rw [hx']
      rw [show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring]
      simpa using hz.mul_left' (c:=2)
    · conv_lhs => rw [hy']
      rw [show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring]
      simpa using hw.mul_left' (c:=2)

/-- A heterogeneous matrix with odd diagonal and even upper-right entry
has trivial kernel on the pairs modulo (2^(k+1),2^k). -/
theorem mixed_two_kernel (A : Mat) (h00 : A 0 0%2=1) (h01 : A 0 1%2=0)
    (h11 : A 1 1%2=1) (k : ℕ) (v : Vec)
    (h0 : (A *ᵥ v) 0 ≡ 0 [ZMOD (2^(k+1):ℤ)])
    (h1 : (A *ᵥ v) 1 ≡ 0 [ZMOD (2^k:ℤ)]) :
    v 0 ≡ 0 [ZMOD (2^(k+1):ℤ)] ∧ v 1 ≡ 0 [ZMOD (2^k:ℤ)] := by
  have hh := h0.of_dvd (show (2:ℤ) ∣ 2^(k+1) from ⟨2^k,by rw [pow_succ];ring⟩)
  change (A *ᵥ v) 0%2=0 at hh
  rw [vec_apply,mod_linear,h00,h01] at hh
  have hx : v 0%2=0 := by omega
  have hx2 : v 0=2*(v 0/2) := by omega
  have hb2 : A 0 1=2*(A 0 1/2) := by omega
  have he0 : (A *ᵥ v) 0=2*(A 0 0*(v 0/2)+(A 0 1/2)*v 1) := by
    rw [vec_apply]
    conv_lhs => rw [hx2,hb2]
    ring
  have he1 : (A *ᵥ v) 1=2*(A 1 0)*(v 0/2)+A 1 1*v 1 := by
    rw [vec_apply]
    conv_lhs => rw [hx2]
    ring
  rw [he0,show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring] at h0
  rw [he1] at h1
  have h0' : A 0 0*(v 0/2)+(A 0 1/2)*v 1 ≡ 0 [ZMOD (2^k:ℤ)] :=
    Int.ModEq.mul_left_cancel' (by decide : (2:ℤ)≠0) (by simpa using h0)
  obtain ⟨hz,hy⟩ := triangular_kernel (A 0 0) (A 0 1/2) (2*A 1 0) (A 1 1) h00
    (by omega) h11 k (v 0/2) (v 1) h0' h1
  refine ⟨?_,hy⟩
  conv_lhs => rw [hx2]
  rw [show (2^(k+1):ℤ)=2*2^k by rw [pow_succ];ring]
  simpa using hz.mul_left' (c:=2)

end TwoAdicUnitKernel
