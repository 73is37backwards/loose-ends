module
public import problems.dense_cyclic_sums.lean.CoreRoomBudget
public import problems.dense_cyclic_sums.lean.CoreLocalReplacement

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

omit [DecidableEq G] [AddCommGroup G] in
lemma nearfullCoreCards_of_dense {ε δ : ℝ} {X Y Z : Finset G}
    (hδ : δ≤ε/100) (hX : (1/2+ε)*(Fintype.card G:ℝ)≤X.card)
    (hY : (1-δ)*(Fintype.card G:ℝ)≤Y.card)
    (hZ : (1-δ)*(Fintype.card G:ℝ)≤Z.card) : NearfullCoreCards ε X Y Z :=
  Or.inl ⟨hX,(mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hY,
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hZ⟩

omit [AddCommGroup G] [DecidableEq G] in
/-- The exact numerical condition of the full local replacement, including
the twelve extra forbidden labels reserved for preceding switches. -/
lemma nearfull_core_local_room {ε : ℝ} {X Y Z : Finset G} {D L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hL : (L:ℝ)+12≤ε*(Fintype.card G:ℝ)/100) : CoreLocalRoom X Y Z D L := by
  have hL' : (L:ℝ)≤ε*(Fintype.card G:ℝ)/100 := by linarith
  have hnε := mul_le_mul_of_nonneg_right hεsmall (Nat.cast_nonneg (Fintype.card G) : (0:ℝ)≤_)
  have hLg : L≤Fintype.card G := by
    apply (Nat.cast_le (α:=ℝ)).mp
    linarith [show (0:ℝ)≤Fintype.card G by positivity]
  obtain ⟨B,hB,hcard⟩ : ∃ B⊆(Finset.univ:Finset G),B.card=L := Finset.exists_subset_card_eq (by simpa using hLg)
  obtain ⟨hv,hw,hu⟩ := nearfull_core_triple_room (BX:=B) (BY:=B) (BZ:=B)
    hε hεsmall hn h hD hL' hcard.le hcard.le hcard.le
  have hRoom := nearfull_core_all_link_room (D:=D) (L:=L+12) hε hεsmall hn h hD (by simpa using hL)
  unfold CoreLocalRoom
  rw [hcard] at hv hw hu
  exact ⟨by omega,by omega,by omega,hRoom⟩

end DenseCyclicSums
