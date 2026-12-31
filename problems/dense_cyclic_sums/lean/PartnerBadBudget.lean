module
public import problems.dense_cyclic_sums.lean.PartnerBad

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Explicit numerical hierarchy for removing the exceptional high-degree
vertices of source §7.2. The floor is exactly the integer threshold for
bad incidence; no asymptotic rounding error is assumed. -/
theorem source_partner_bad_budget {X Y Z : Finset G} {ell : ℕ} {ε κ : ℝ}
    (P : SourcePartnerData X Y Z ell ε) (hκ : 0<κ)
    (hell : 3≤(ell:ℝ)*κ^2) :
    let F := partnerBadEdges X Y Z P.param ε
    let D : ℕ := ⌊κ*(Fintype.card G:ℝ)⌋₊
    let B := badPartnerVertices F D
    let F' := restrictedBadEdges F D
    (B.card:ℝ)≤κ*(Fintype.card G:ℝ) ∧
    (D:ℝ)≤κ*(Fintype.card G:ℝ) ∧
    (∀ x,(F'.filter (fun e=>e.1=x)).card≤D) ∧
    (∀ y,(F'.filter (fun e=>e.2.1=y)).card≤D) ∧
    (∀ z,(F'.filter (fun e=>e.2.2=z)).card≤D) ∧
    ((signedVertsPiece B).x.card:ℝ)≤κ*(Fintype.card G:ℝ) ∧
    ((signedVertsPiece B).y.card:ℝ)≤κ*(Fintype.card G:ℝ) ∧
    ((signedVertsPiece B).z.card:ℝ)≤κ*(Fintype.card G:ℝ) := by
  dsimp only
  let n : ℝ := Fintype.card G
  let F := partnerBadEdges X Y Z P.param ε
  let D : ℕ := ⌊κ*n⌋₊
  let B := badPartnerVertices F D
  let F' := restrictedBadEdges F D
  have hn : 0<n := by
    change 0<(Fintype.card G:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have he : 0<(ell:ℝ) := by
    by_contra hn
    have hh : (ell:ℝ)=0 := le_antisymm (le_of_not_gt hn) (by positivity)
    rw [hh,zero_mul] at hell
    norm_num at hell
  have hD : (D:ℝ)≤κ*n := Nat.floor_le (by positivity)
  have hD' : κ*n<(D:ℝ)+1 := Nat.lt_floor_add_one _
  have hF : (F.card:ℝ)≤n^2/(ell:ℝ) := P.badCount
  have hBF := badPartnerVertices_bound F D
  have hBFr : ((D:ℝ)+1)*(B.card:ℝ)≤3*(F.card:ℝ) := by exact_mod_cast hBF
  have hBn : (B.card:ℝ)≤κ*n := by
    have h1 := mul_le_mul_of_nonneg_right hD'.le (show 0≤(B.card:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ)≤3)
    have h3 := mul_le_mul_of_nonneg_right hell (sq_nonneg n)
    have h4 : 3*(n^2/(ell:ℝ))≤κ^2*n^2 := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ he).mpr
      nlinarith
    have h5 : κ*n*(B.card:ℝ)≤κ*n*(κ*n) := by nlinarith
    exact (mul_le_mul_iff_right₀ (mul_pos hκ hn)).mp h5
  have hsize := signedPieceVerts_card (signedVertsPiece B)
  rw [signedVertsPiece_inverse] at hsize
  have hx : ((signedVertsPiece B).x.card:ℝ)≤B.card := by
    exact_mod_cast (show (signedVertsPiece B).x.card≤B.card by omega)
  have hy : ((signedVertsPiece B).y.card:ℝ)≤B.card := by
    exact_mod_cast (show (signedVertsPiece B).y.card≤B.card by omega)
  have hz : ((signedVertsPiece B).z.card:ℝ)≤B.card := by
    exact_mod_cast (show (signedVertsPiece B).z.card≤B.card by omega)
  refine ⟨hBn,hD,?_,?_,?_,hx.trans hBn,hy.trans hBn,hz.trans hBn⟩
  · intro x
    exact (partnerDegree_zero F' x) ▸ restrictedBad_degree F D (0,x)
  · intro y
    exact (partnerDegree_one F' y) ▸ restrictedBad_degree F D (1,y)
  · intro z
    exact (partnerDegree_two F' z) ▸ restrictedBad_degree F D (2,z)

end DenseCyclicSums
