module


public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioDivisors
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Witness

@[expose] public section
open MeasureTheory Set
namespace Occupancy
noncomputable section
theorem ratioSet_divisor_pair (P:Finset ℕ) (ω:PrimeBits P) (η x:ℝ)
    (hp:∀i:P,Nat.Prime i.val) (hx:x∈ratioSet P ω η) :
    ∃ d d':ℕ, 0<d ∧ 0<d' ∧ Squarefree (d*d') ∧ d*d'∣selectedProduct P ω ∧
      |Real.log d'-Real.log d-x|≤η := by
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
  have hc : signedShift P ω σ∈ratioCenters P ω :=
    Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩
  obtain ⟨d,d',hd,hd',hsq,hdiv,heq⟩ := signedShift_squarefree_pair P ω _ hp hc
  refine ⟨d,d',hd,hd',hsq,hdiv,?_⟩
  rw [← heq]
  exact abs_le.mpr ⟨by linarith [hσ.2],by linarith [hσ.1]⟩
theorem ratioSet_overlap (P:Finset ℕ) (ω:PrimeBits P) (p n:ℕ)
    (hp:∀i:P,Nat.Prime i.val) (hn:n≠0) (hdiv:∀i∈selectedIndices ω,i.val∣n)
    (hx:Real.log p∈ratioSet P ω (Real.log 2/4)) :
    ∃ u:ℝ,Ico u (u+1/2) ⊆ cover 1 (divisorCenters n) ∩
        shift (cover 1 (divisorCenters n)) (Real.logb 2 p) := by
  obtain ⟨d,d',hd,hd',_,hpair,hlog⟩ := ratioSet_divisor_pair P ω _ _ hp hx
  have hpn := selectedProduct_dvd P ω n hp hdiv
  have hddn := hpair.trans hpn
  have hdvd : d∣n := (dvd_mul_right d d').trans hddn
  have hd'vd : d'∣n := (dvd_mul_left d' d).trans hddn
  have hlog' : |Real.log ((d':ℝ)/d)-Real.log p|≤Real.log 2/4 := by
    rwa [Real.log_div (by exact_mod_cast hd'.ne') (by exact_mod_cast hd.ne')]
  exact witness_overlap n p d d' (Nat.mem_divisors.mpr ⟨hdvd,hn⟩) (Nat.mem_divisors.mpr ⟨hd'vd,hn⟩)
    (log_ratio_to_dyadic p d d' hd hd' hlog')
end
end Occupancy

