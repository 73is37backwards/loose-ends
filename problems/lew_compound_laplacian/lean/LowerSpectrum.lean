module
public import problems.lew_compound_laplacian.lean.LowerBitset
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open Finset Matrix
namespace LewLower
open Lew.Bits Lew.Fermion
noncomputable section

/-- Upper Rayleigh variational inequality obtained from the supplied spectral diagonalization. -/
theorem rayleigh_le_of_eigen_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Matrix Ω Ω ℝ) (H : M.IsHermitian) (lam : ℝ)
    (hlam : ∀ i, H.eigenvalues i ≤ lam)
    (f : Ω → ℝ) (hf : (Lew.Pinning.Wave.wgt f).mass ≠ 0) :
    Lew.Pinning.Wave.energy M f ≤ lam := by
  let U := (H.eigenvectorUnitary : Matrix Ω Ω ℝ)
  let d : Ω → ℝ := fun i => lam-H.eigenvalues i
  have hD : (Matrix.diagonal d).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; by_cases h : i=j <;> simp [Matrix.diagonal,eq_comm,h]) ?_
    intro x
    simp only [Matrix.mulVec_diagonal, star_trivial,dotProduct]
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ x i * (d i * x i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hlam i)) (sq_nonneg (x i))]
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : M = U * (Matrix.diagonal H.eigenvalues) * Uᴴ := by
    conv_lhs => rw [H.spectral_theorem]
    simp [U,Matrix.star_eq_conjTranspose]
  have hshift : lam • (1 : Matrix Ω Ω ℝ) - M = U * Matrix.diagonal d * Uᴴ := by
    have hd : Matrix.diagonal d = lam • (1 : Matrix Ω Ω ℝ) - Matrix.diagonal H.eigenvalues := by
      ext i j; by_cases h : i=j <;> simp [d,h]
    rw [hd,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,hU,← he]
  have hP : (lam • (1 : Matrix Ω Ω ℝ) - M).PosSemidef := by
    rw [hshift]
    exact hD.mul_mul_conjTranspose_same U
  have hp := hP.dotProduct_mulVec_nonneg f
  change 0 ≤ (star f) ⬝ᵥ ((lam • (1 : Matrix Ω Ω ℝ) - M) *ᵥ f) at hp
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,star_trivial] at hp
  have hm : 0 < (Lew.Pinning.Wave.wgt f).mass := lt_of_le_of_ne (by
    unfold Lew.Pinning.Wave.wgt Lew.Pinning.Weight.mass
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hf.symm
  unfold Lew.Pinning.Wave.energy
  apply (div_le_iff₀ hm).mpr
  unfold Lew.Pinning.Wave.num Lew.Pinning.Wave.wgt Lew.Pinning.Weight.mass
  simp only [Matrix.mulVec,dotProduct] at hp
  simp only [sq,← Finset.mul_sum,mul_assoc]
  linarith

theorem lew_below_top {n k : ℕ} (T : Finset (Fin n × Fin n))
    (H : ∀ e∈T, e.1 ≠ e.2) (hk : k≤n)
    (f : SectorCfg n k → ℝ) (hf : (Lew.Pinning.Wave.wgt f).mass ≠ 0) :
    Lew.Pinning.Wave.energy (lewMatrix T Prod.fst Prod.snd) f ≤
      largestLew T Prod.fst Prod.snd H hk := by
  let M := particleMatrix (k:=k) T Prod.fst Prod.snd
  let hM := lew_hermitian (k:=k) T Prod.fst Prod.snd H
  apply rayleigh_le_of_eigen_bound M hM _ _ f hf
  intro i
  let e : Fin (Fintype.card (SectorCfg n k)) ≃ SectorCfg n k := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := rfl
  rw [he]
  exact largest_dominates T Prod.fst Prod.snd H hk _

/-- Same statement and vertex/edge convention as the unrestricted spectral upper bound. -/
theorem lew_spectral_lower_cube (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hkn : k≤n),
      (k:ℝ)^4 ≤ 8388608 * (LewSharpOrder.largestMk G hkn - (Nat.card G.edgeSet : ℝ))^3 := by
  classical
  obtain ⟨n,A,hA,f,hf,hlower⟩ := lew_rayleigh_lower k hk
  let T := edgeSet A
  let G := hA.toGraph
  have hkn : k≤n := by
    by_contra! h
    apply hf
    unfold Lew.Pinning.Wave.wgt Lew.Pinning.Weight.mass
    apply Finset.sum_eq_zero
    intro x _
    have hx : weight x.val ≤ n := by
      unfold weight
      calc _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
           _ = _ := by simp
    rw [x.prop] at hx
    omega
  have hT : T = LewSharpOrder.graphEdges G.Adj := by
    ext e
    simp [T,edgeSet,LewSharpOrder.graphEdges,G,Matrix.IsAdjMatrix.toGraph]
  have hE (e : Fin n × Fin n) (he : e ∈ T) : e.1 ≠ e.2 := ne_of_lt (edgeSet_lt A e he)
  have htop : Lew.Pinning.Wave.energy (lewMatrix T Prod.fst Prod.snd) f ≤
      LewSharpOrder.largestMk G hkn := by
    unfold LewSharpOrder.largestMk
    rw [hT]
    exact lew_below_top _ _ hkn f hf
  have hcard : (T.card : ℝ) = Nat.card G.edgeSet := by
    rw [hT, LewSharpOrder.graphEdges_card, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  refine ⟨n,G,hkn,?_⟩
  have hgain : Lew.Pinning.Wave.energy (lewMatrix T Prod.fst Prod.snd) f - T.card ≤
      LewSharpOrder.largestMk G hkn - Nat.card G.edgeSet := by rw [← hcard]; linarith
  have hcube := pow_le_pow_left₀ (show 0 ≤ Lew.Pinning.Wave.energy (lewMatrix T Prod.fst Prod.snd) f - T.card from by
    by_contra! hneg
    have hbad : (Lew.Pinning.Wave.energy (lewMatrix T Prod.fst Prod.snd) f - T.card)^3 < 0 := by
      nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hneg.ne) hneg]
    exact (not_lt_of_ge (le_trans (by positivity : 0 ≤ (k:ℝ)^4) hlower)) (by linarith)) hgain 3
  exact hlower.trans (by linarith)

end
end LewLower
#print axioms LewLower.lew_spectral_lower_cube
