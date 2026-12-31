module
public import problems.dense_cyclic_sums.lean.FractionalAveraging

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G C : Type*} [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- Density margin gives a full-weight matching with uniformly small individual
edge weights. The only external fact here is the general finite LP duality. -/
theorem density_fractional (I : DenseInstance G C)
    (hLP : FractionalDuality (G:=G) (C:=C)) {ε : ℝ} (hε : 0<ε)
    (hXY : I.X.card=I.Y.card) (hYZ : I.Y.card≤I.Z.card)
    (hs : (1/2+ε)*(Fintype.card G:ℝ)≤I.support.card)
    (hz : (1-ε/2)*(Fintype.card G:ℝ)≤I.Z.card) :
    ∃ w, IsFractionalMatching I.edges w ∧ totalWeight I.edges w=I.X.card ∧
      ∀ e, w e≤(4/ε+1)/(Fintype.card G:ℝ) := by
  let n : ℝ := Fintype.card G
  have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α:=G)
  have hspos : 0<(I.support.card:ℝ) := (mul_pos (by linarith) hn).trans_le hs
  have hX : I.X.Nonempty := by
    rw [← Finset.card_pos]
    have hb : I.support.card≤I.X.card := Finset.card_image_le
    exact (by exact_mod_cast hspos : 0<I.support.card).trans_le hb
  have hB : 0<4/ε := div_pos (by norm_num) hε
  have hBK : n≤(4/ε)*(ε*n/4) := by
    have h : (4/ε)*(ε*n/4)=n := by field_simp
    rw [h]
  have hbudget : 0≤2*(I.support.card:ℝ)+2*I.Z.card-3*n-3*(ε*n/4) := by
    dsimp [n] at *
    nlinarith [mul_nonneg hε.le hn.le]
  exact average_fractionalMatching I hLP hX hXY hYZ (4/ε) (ε*n/4) hB hBK hbudget

end DenseCyclicSums
