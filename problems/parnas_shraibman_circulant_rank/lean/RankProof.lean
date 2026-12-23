module

public import problems.parnas_shraibman_circulant_rank.lean.PairBlocks

set_option warningAsError true
@[expose] public section

open scoped BigOperators
open Matrix

namespace ParnasRank

variable {h : ℕ}

def GoodSign (S : Fin h → Fin h → Bool) : Prop :=
  (∀ i, S i i = true) ∧ (∀ i j, i ≠ j → S j i = !(S i j))

theorem baseSign_good : GoodSign (baseSign (h := h)) := by
  constructor
  · intro i; simp [baseSign]
  · intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · simp [baseSign, hij.le, not_le.mpr hij]
    · simp [baseSign, hij.le, not_le.mpr hij]

theorem flipSign_good (hh : 4 ≤ h) : GoodSign (flipSign (h := h)) := by
  obtain ⟨hb1, hb2⟩ := baseSign_good (h := h)
  constructor
  · intro i
    simp [flipSign, show ¬ (i.val = h-3 ∧ i.val = h-1) by omega,
      show ¬ (i.val = h-1 ∧ i.val = h-3) by omega, hb1 i]
  · intro i j hne
    have hb := hb2 i j hne
    have he : ((j.val = h-3 ∧ i.val = h-1) ∨ (j.val = h-1 ∧ i.val = h-3)) ↔
        ((i.val = h-3 ∧ j.val = h-1) ∨ (i.val = h-1 ∧ j.val = h-3)) := by tauto
    simp only [flipSign,he]
    split_ifs with h <;> simp [hb]

variable {F : Type*} [Field F]

def sig (b : Bool) : F := if b then 1 else -1

def signMat (S : Fin h → Fin h → Bool) : Matrix (Fin h) (Fin h) F :=
  fun i j => sig (S i j)

theorem sig_not (b : Bool) : sig (F:=F) (!b) = -sig b := by cases b <;> simp [sig]

theorem signMat_add_transpose {S : Fin h → Fin h → Bool} (hs : GoodSign S) :
    signMat (F:=F) S + (signMat S)ᵀ = (2:F) • (1 : Matrix (Fin h) (Fin h) F) := by
  ext i j
  by_cases he : i=j
  · subst j; simp [signMat,hs.1,sig]; ring
  · simp [signMat,hs.2 i j he,sig_not,he]

theorem signMat_surjective [LinearOrder F] [IsStrictOrderedRing F] {S : Fin h → Fin h → Bool} (hs : GoodSign S) :
    Function.Surjective (signMat (F:=F) S).mulVecLin := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change (signMat (F:=F) S) *ᵥ x = 0 at hx
  have hy : x ⬝ᵥ (signMat (F:=F) S)ᵀ *ᵥ x = 0 := by
    rw [Matrix.dotProduct_transpose_mulVec,hx,dotProduct_zero]
  have he := congrArg (fun (C : Matrix (Fin h) (Fin h) F) => x ⬝ᵥ C *ᵥ x) (signMat_add_transpose (F:=F) hs)
  simp only [Matrix.add_mulVec, hx, hy, zero_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at he
  have hxx : x ⬝ᵥ x = 0 := by
    have := (mul_eq_zero.mp he.symm).resolve_left (by norm_num : (2:F) ≠ 0)
    exact this
  exact dotProduct_self_eq_zero.mp hxx

/-- The sum-and-difference subspace, a copy of F × F^h. -/
def embed : (F × (Fin h → F)) →ₗ[F] (Fin h × Bool → F) where
  toFun w x := w.1+sig x.2*w.2 x.1
  map_add' u v := by ext x; simp [mul_add]; ring
  map_smul' c w := by ext x; simp; ring

theorem embed_apply (c : F) (v : Fin h → F) (i : Fin h) (b : Bool) :
    embed (F:=F) (c,v) (i,b) = c+sig b*v i := rfl

theorem embed_injective [LinearOrder F] [IsStrictOrderedRing F] (hh : 0<h) : Function.Injective (embed (F:=F) (h:=h)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨c,v⟩ he
  have ht (i : Fin h) : c+v i=0 := by
    have hv := congrFun he (i,true)
    simpa [embed,sig] using hv
  have hf (i : Fin h) : c-v i=0 := by
    have hv := congrFun he (i,false)
    simpa [embed,sig,sub_eq_add_neg] using hv
  have hc : c=0 := by
    have h1 := ht ⟨0,hh⟩
    have h2 := hf ⟨0,hh⟩
    linarith
  have hv : v=0 := by ext i; have := ht i; simp [hc] at this; exact this
  exact Prod.ext hc hv

def vecSD (u v : Fin h → F) : Fin h × Bool → F := fun x => u x.1+sig x.2*v x.1

theorem block_mul_vecSD (S : Fin h → Fin h → Bool) (u v : Fin h → F) :
    (blockMat (F:=F) S) *ᵥ vecSD u v = embed (∑ j, u j, signMat S *ᵥ v) := by
  ext x
  obtain ⟨i,b⟩ := x
  simp only [Matrix.mulVec, dotProduct,Fintype.sum_prod_type, Fintype.sum_bool,embed_apply]
  have he (j : Fin h) :
      blockMat S (i,b) (j,true) * vecSD u v (j,true) +
        blockMat S (i,b) (j,false) * vecSD u v (j,false) =
      u j + sig b * (signMat S i j * v j) := by
    cases b <;> cases hs : S i j <;> simp [blockMat,chosen,vecSD,signMat,sig,hs]
  rw [Finset.sum_congr rfl (fun j _ => he j),Finset.sum_add_distrib,Finset.mul_sum]

theorem vecSD_surjective [LinearOrder F] [IsStrictOrderedRing F] (w : Fin h × Bool → F) :
    ∃ u v : Fin h → F, w = vecSD u v := by
  refine ⟨fun i => (w (i,true)+w (i,false))/2, fun i => (w (i,true)-w (i,false))/2,?_⟩
  ext x
  obtain ⟨i,b⟩ := x
  cases b <;> simp [vecSD,sig] <;> ring

theorem rank_blockMat [LinearOrder F] [IsStrictOrderedRing F] {S : Fin h → Fin h → Bool} (hh : 0<h) (hs : GoodSign S) :
    (blockMat (F:=F) S).rank = h+1 := by
  have hr : LinearMap.range (blockMat (F:=F) S).mulVecLin = LinearMap.range (embed (F:=F) (h:=h)) := by
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨u,v,rfl⟩ := vecSD_surjective x
      exact ⟨(∑ j, u j, signMat S *ᵥ v), (block_mul_vecSD S u v).symm⟩
    · rintro ⟨⟨c,z⟩,rfl⟩
      obtain ⟨v,hv⟩ := signMat_surjective (F:=F) hs z
      let u : Fin h → F := fun i => if i=⟨0,hh⟩ then c else 0
      have hu : ∑ j,u j = c := by simp [u]
      refine ⟨vecSD u v,?_⟩
      change blockMat S *ᵥ vecSD u v = embed (c,z)
      rw [block_mul_vecSD,hu]
      rw [Matrix.mulVecLin_apply] at hv
      rw [hv]
  rw [Matrix.rank,hr,LinearMap.finrank_range_of_inj (embed_injective (F:=F) hh)]
  simp [Module.finrank_prod,add_comm]

end ParnasRank
