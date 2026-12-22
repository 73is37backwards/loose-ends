module

public import problems.croot_fourier_restriction.lean.Algebra
public import problems.croot_fourier_restriction.lean.Block
public import problems.croot_fourier_restriction.lean.FourierBasic

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section

def parityBlock (d x : ℕ) : ℂ :=
  if hx : x<2^d then (parity (bitEquiv d ⟨x,hx⟩):ℂ) else 0

def scoreBlock (d x : ℕ) : ℂ :=
  if hx : x<2^d then (majorityScore (bitEquiv d ⟨x,hx⟩):ℂ) else 0

theorem parity_fourier (p m : ℕ) (hQ : 2^(2*m)≤p) (a : Fin p) :
    ‖fourier p (parityBlock (2*m)) a‖ ≤ (7/2:ℝ)^m := by
  let d := 2*m
  let z := cis ((a.val:ℝ)/p)
  have he : fourier p (parityBlock d) a = ∑ x : Fin (2^d), (parity (bitEquiv d x):ℂ)*z^(x.val) := by
    unfold fourier
    have hc : (∑ x∈range p,parityBlock d x * cis ((a.val:ℝ)/p*x)) =
        ∑ x∈range (2^d),parityBlock d x * cis ((a.val:ℝ)/p*x) := by
      symm
      apply sum_subset (range_mono hQ)
      intro x hx hx'
      simp only [mem_range] at hx'
      simp [parityBlock,d,hx']
    rw [hc,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro x hx
    dsimp [parityBlock,z]
    rw [ite_eq_left x.isLt,← cis_nat]
    congr 2
    ring
  change ‖fourier p (parityBlock d) a‖ ≤ _
  rw [he]
  have hsum : (∑ x : Fin (2^d), (parity (bitEquiv d x):ℂ)*z^(x.val)) =
      ∑ b : Fin d→Bool, (parity b:ℂ)*z^(bitIndex b) := by
    apply Fintype.sum_equiv (bitEquiv d)
    intro x
    simp [bitIndex]
  rw [hsum]
  have hprod : (∑ b : Fin d→Bool, (parity b:ℂ)*z^(bitIndex b)) =
      ∏ j : Fin d,(1-z^(2^(j:ℕ))) := by
    rw [binary_product_expand]
    apply sum_congr rfl
    intro b hb
    rw [binary_factor,bitIndex_eq_sum]
    simp [parity,weight]
  rw [hprod,Fin.prod_univ_eq_prod_range (fun j : ℕ => 1-z^(2^j))]
  exact binary_product_bound m z (norm_cis _)


#print axioms parity_fourier
end
end CrootRestriction

