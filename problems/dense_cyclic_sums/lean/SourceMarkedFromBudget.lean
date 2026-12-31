module
public import problems.dense_cyclic_sums.lean.SourceMarkedCatalogue
public import problems.dense_cyclic_sums.lean.NearFullBudget

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Instantiate the uniform raw family, enlargement and marking at the
previously chosen numerical hierarchy. No form-specific premise remains. -/
theorem nearfull_marked_catalogue {ε α : ℝ} {ellMin mMin : ℕ}
    {T : NearfullConstants ε α ellMin} (U : NearfullSizes T (Fintype.card G) mMin)
    {X Y Z : Finset G} (P : SourcePartnerData X Y Z T.ell ε)
    (hε : 0<ε) (hεsmall : ε≤1/100) (h : NearfullCoreCards ε X Y Z) :
    Nonempty (SourceMarkedCatalogue X Y Z P.param ε T.β U.D U.q nearfullLocalSize) := by
  let : NeZero T.ell := ⟨Nat.ne_of_gt T.ell_pos⟩
  have hb := source_partner_bad_budget P T.κ_pos (by linarith [T.ell_bad])
  dsimp only at hb
  rw [←U.threshold_floor] at hb
  obtain ⟨hBC,hDC,hDx,hDy,hDz,hBx,hBy,hBz⟩ := hb
  have hB : PieceSizeLE (signedVertsPiece (badPartnerVertices (partnerBadEdges X Y Z P.param ε) U.D)) U.D := by
    refine ⟨?_,?_,?_⟩ <;> apply (Nat.cast_le (α:=ℝ)).mp
    · have hlt : (((signedVertsPiece (badPartnerVertices (partnerBadEdges X Y Z P.param ε) U.D)).x.card):ℝ)<(U.D:ℝ)+1 := hBx.trans_lt U.D_next
      exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hlt : _ < U.D+1))
    · have hlt : (((signedVertsPiece (badPartnerVertices (partnerBadEdges X Y Z P.param ε) U.D)).y.card):ℝ)<(U.D:ℝ)+1 := hBy.trans_lt U.D_next
      exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hlt : _ < U.D+1))
    · have hlt : (((signedVertsPiece (badPartnerVertices (partnerBadEdges X Y Z P.param ε) U.D)).z.card):ℝ)<(U.D:ℝ)+1 := hBz.trans_lt U.D_next
      exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hlt : _ < U.D+1))
  have hfamily := U.family_ban U.D U.q U.D_le le_rfl
  have hfR : (U.D:ℝ)+18*U.q+16≤ε*(Fintype.card G:ℝ)/100 := by
    have hbR : (U.D:ℝ)+(U.q:ℝ)*nearfullLocalSize+2*nearfullLocalSize≤U.L := by exact_mod_cast hfamily
    norm_num [nearfullLocalSize] at hbR
    linarith [U.L_room, Nat.cast_nonneg (α:=ℝ) U.q]
  have hDs : (U.D:ℝ)≤ε*(Fintype.card G:ℝ)/100 := by
    linarith [mul_le_mul_of_nonneg_right T.κ_eps (Nat.cast_nonneg (α:=ℝ) (Fintype.card G)),U.D_le]
  apply exists_source_marked_catalogue X Y Z P.param U.D U.D U.q U.m nearfullLocalSize hε hεsmall U.εn h hDs hB hfR
    T.β_pos (by linarith [T.β_small]) (by linarith [T.β_mark]) U.m_lo (by decide)
    (by have hg := T.ell_good; norm_num [nearfullLocalSize] at hg ⊢; linarith) U.m_enlarge
  linarith [U.mark_budget]

end DenseCyclicSums
