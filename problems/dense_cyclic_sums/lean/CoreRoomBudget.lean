module
public import problems.dense_cyclic_sums.lean.CoreRotation

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- The density assumptions on a cyclically ordered triple of core classes.
At most one class is sparse, and even it is strictly above half density. -/
def NearfullCoreCards (ε : ℝ) (X Y Z : Finset G) : Prop :=
  let n : ℝ := Fintype.card G
  (((1/2+ε)*n≤X.card ∧ (1-ε/100)*n≤Y.card ∧ (1-ε/100)*n≤Z.card) ∨
    ((1-ε/100)*n≤X.card ∧ (1/2+ε)*n≤Y.card ∧ (1-ε/100)*n≤Z.card) ∨
    ((1-ε/100)*n≤X.card ∧ (1-ε/100)*n≤Y.card ∧ (1/2+ε)*n≤Z.card))

omit [DecidableEq G] [AddCommGroup G] in
lemma nearfullCoreCards_rotate {ε : ℝ} {X Y Z : Finset G}
    (h : NearfullCoreCards ε X Y Z) : NearfullCoreCards ε Y Z X := by
  unfold NearfullCoreCards at *
  tauto

omit [DecidableEq G] [AddCommGroup G] in
/-- Exact integer room for both steps of the three-edge common-link switch. -/
lemma nearfull_core_link_room {ε : ℝ} {X Y Z : Finset G} {D L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hL : (L:ℝ)≤ε*(Fintype.card G:ℝ)/100) : CoreLinkRoom X Y Z D L := by
  let n := Fintype.card G
  have hy : Y.card≤n := Finset.card_le_univ _
  have he : ε*(n:ℝ)≤(n:ℝ)/100 := by
    have H := mul_le_mul_of_nonneg_right hεsmall (Nat.cast_nonneg n)
    linarith
  change (n-Y.card)+3*L+3+2*D+n<2*X.card ∧
    2*(n-Y.card)+4*L+4+4*D+n<2*Z.card
  change (D:ℝ)≤ε*(n:ℝ)/100 at hD
  change (L:ℝ)≤ε*(n:ℝ)/100 at hL
  change 100≤ε*(n:ℝ) at hn
  unfold NearfullCoreCards at h
  change (((1/2+ε)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1/2+ε)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1/2+ε)*(n:ℝ)≤Z.card)) at h
  constructor <;> (apply (Nat.cast_lt (α:=ℝ)).mp; push_cast [Nat.cast_sub hy]) <;>
    rcases h with ⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩ <;> linarith

omit [DecidableEq G] [AddCommGroup G] in
lemma nearfull_core_all_link_room {ε : ℝ} {X Y Z : Finset G} {D L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hL : (L:ℝ)≤ε*(Fintype.card G:ℝ)/100) : CoreAllLinkRoom X Y Z D L :=
  ⟨nearfull_core_link_room hε hεsmall hn h hD hL,
    nearfull_core_link_room hε hεsmall hn (nearfullCoreCards_rotate h) hD hL,
    nearfull_core_link_room hε hεsmall hn (nearfullCoreCards_rotate (nearfullCoreCards_rotate h)) hD hL⟩

omit [DecidableEq G] [AddCommGroup G] in
/-- Exact integer room for the three successive choices in the local
replacement gadget, after any cyclic rotation of the core classes. -/
lemma nearfull_core_triple_room {ε : ℝ} {X Y Z BX BY BZ : Finset G} {D L : ℕ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hL : (L:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hx : BX.card≤L) (hy : BY.card≤L) (hz : BZ.card≤L) :
    Fintype.card G+BX.card+BZ.card+2 < X.card+Z.card ∧
    2*Fintype.card G+2*BX.card+BY.card+3+D < 2*X.card+Y.card ∧
    2*Fintype.card G+BY.card+2*BZ.card+4+2*D < Y.card+2*Z.card := by
  let n := Fintype.card G
  have he : ε*(n:ℝ)≤(n:ℝ)/100 := by
    have H := mul_le_mul_of_nonneg_right hεsmall (Nat.cast_nonneg n)
    linarith
  have hx' : (BX.card:ℝ)≤(L:ℝ) := by exact_mod_cast hx
  have hy' : (BY.card:ℝ)≤(L:ℝ) := by exact_mod_cast hy
  have hz' : (BZ.card:ℝ)≤(L:ℝ) := by exact_mod_cast hz
  change n+BX.card+BZ.card+2 < X.card+Z.card ∧
    2*n+2*BX.card+BY.card+3+D < 2*X.card+Y.card ∧
    2*n+BY.card+2*BZ.card+4+2*D < Y.card+2*Z.card
  change (D:ℝ)≤ε*(n:ℝ)/100 at hD
  change (L:ℝ)≤ε*(n:ℝ)/100 at hL
  change 100≤ε*(n:ℝ) at hn
  unfold NearfullCoreCards at h
  change (((1/2+ε)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1/2+ε)*(n:ℝ)≤Y.card ∧ (1-ε/100)*(n:ℝ)≤Z.card) ∨
    ((1-ε/100)*(n:ℝ)≤X.card ∧ (1-ε/100)*(n:ℝ)≤Y.card ∧ (1/2+ε)*(n:ℝ)≤Z.card)) at h
  refine ⟨?_,?_,?_⟩ <;> (apply (Nat.cast_lt (α:=ℝ)).mp; push_cast) <;>
    rcases h with ⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩|⟨hX,hY,hZ⟩ <;> linarith

end DenseCyclicSums
