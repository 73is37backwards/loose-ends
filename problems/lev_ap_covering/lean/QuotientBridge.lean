module

public import problems.lev_ap_covering.lean.Modular
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card

@[expose] public section


namespace LevCover

noncomputable section

variable {d p : ℕ} [Fact p.Prime]

def matVecHom (M : Fin d → Fin d → ℤ) : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun := matVec M
  map_zero' := by ext i; simp [matVec]
  map_add' := matVec_add M

def basisLattice (M : Fin d → Fin d → ℤ) : AddSubgroup (Fin d → ℤ) :=
  (matVecHom M).range

def residueHom : (Fin d → ℤ) →+ (Fin d → ZMod p) where
  toFun := residue
  map_zero' := by ext i; simp [residue]
  map_add' := by intro x y; ext i; simp [residue]

theorem quotient_type_bridge (M : Fin d → Fin d → ℤ) (hd : 0 < d)
    (e : ((Fin d → ℤ) ⧸ basisLattice M) ≃+ (Fin (d-1) → ZMod p)) :
    (modImage (p := p) M).card = p ∧
    ∀ z : Fin d → ℤ, ∃ w, matVec M w = fun i => (p : ℤ) * z i := by
  classical
  let H := basisLattice M
  let r : (Fin d → ℤ) →+ (Fin d → ZMod p) := residueHom
  have hpZ : ∀ z : Fin d → ℤ, ∃ w, matVec M w = fun i => (p : ℤ) * z i := by
    intro z
    have hz : (p • z : Fin d → ℤ) ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff (p • z)).mp
      apply e.injective
      change e ((QuotientAddGroup.mk' H) (p • z)) = e 0
      rw [map_nsmul, map_nsmul, map_zero]
      ext i
      simp [nsmul_eq_mul]
    change ∃ w, matVec M w = (p • z : Fin d → ℤ) at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨w, hw.trans ?_⟩
    ext i
    simp
  have hker : r.ker ≤ H := by
    intro x hx
    have hz : ∀ i, ∃ k : ℤ, x i = (p : ℤ) * k := by
      intro i
      have h := congrFun (AddMonoidHom.mem_ker.mp hx) i
      change (x i : ZMod p) = 0 at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    choose z hz using hz
    obtain ⟨w, hw⟩ := hpZ z
    refine ⟨w, ?_⟩
    change matVec M w = x
    ext i
    rw [hw, hz]
  have hsurj : Function.Surjective r := residue_lift
  have hidx : H.index = p^(d-1) := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hind := AddSubgroup.index_map_eq H hsurj hker
  have hcard := (H.map r).index_mul_card
  have hdom : Nat.card (Fin d → ZMod p) = p^d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hind, hidx, hdom] at hcard
  have hpow : p^d = p^(d-1)*p := by
    conv_lhs => rw [show d = (d-1)+1 by omega, pow_succ]
  rw [hpow] at hcard
  have hsize : Nat.card (H.map r) = p :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) hcard
  have hmem : ∀ b : Fin d → ZMod p, b ∈ modImage M ↔ b ∈ H.map r := by
    intro b
    constructor
    · intro hb
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hv⟩ := residue_lift u
      refine ⟨matVec M v, ⟨v, rfl⟩, ?_⟩
      change residue (matVec M v) = b
      rw [residue_matVec, hv, hu]
    · rintro ⟨x, ⟨v, hv⟩, hx⟩
      change matVec M v = x at hv
      change residue x = b at hx
      apply Finset.mem_image.mpr
      refine ⟨residue v, Finset.mem_univ _, ?_⟩
      rw [← residue_matVec, hv, hx]
  have heq : (↑(modImage (p := p) M) : Set (Fin d → ZMod p)) = ↑(H.map r) :=
    Set.ext hmem
  refine ⟨?_, hpZ⟩
  have heqcard := congrArg Set.ncard heq
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at heqcard
  exact heqcard.trans hsize

end

end LevCover
