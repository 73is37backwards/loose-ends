module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset

/-- All rank tapes from a parameter map, retaining only actual orders.
Filtering is independent of the palette and its core. -/
noncomputable def fsFamilyTapes (n k m : ℕ) (P : (Fin m→Fin n)→ℕ→ℕ) :
    Finset (List (ℕ×ℕ)) := by
  classical
  exact (univ.image (fun p=>tape n k (P p))).filter (WordRealized n k)

theorem fsFamilyTapes_card (n k m : ℕ) (P : (Fin m→Fin n)→ℕ→ℕ)
    (hm : m≤10) (hn : n≤2*k) (hk : 1≤k) :
    (fsFamilyTapes n k m P).card≤2^10*k^10 := by
  classical
  unfold fsFamilyTapes
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ (2*k)^m := Nat.pow_le_pow_left hn _
    _ ≤ (2*k)^10 := pow_le_pow_right' (by omega) hm
    _ = _ := by rw [mul_pow]

theorem fsFamilyTapes_mem (n k m : ℕ) (P : (Fin m→Fin n)→ℕ→ℕ)
    (p : Fin m→Fin n) (hp : RankOrder n (P p)) :
    tape n k (P p)∈fsFamilyTapes n k m P := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,⟨P p,hp,rfl⟩⟩

noncomputable def fsFamily_fromMap (b n k m : ℕ) (P : (Fin m→Fin n)→ℕ→ℕ)
    (hm : m≤10) (hn : n≤2*k) (hk : 1≤k)
    (cover : ∀ S G tiny : Finset ℕ, S.card≤2^b →
      (Finset.Icc 1 k\G).card≤2^(12*b) → tiny.card≤12 →
      ∃ B : Finset (ℕ×ℕ),10^26*B.card≤k*k ∧
        ∀ j u,1≤j → j≤k → 1≤u → u≤k → (j,u)∉B →
          ∃ p,RankOrder n (P p) ∧ fsGoodTape k (fsL b) S G tiny j u (tape n k (P p))) :
    FullTapeFamily b n k := by
  classical
  refine ⟨fsFamilyTapes n k m P,fsFamilyTapes_card n k m P hm hn hk,?_,?_⟩
  · intro W hW
    exact (Finset.mem_filter.mp hW).2
  · intro S G tiny hS hG htiny
    obtain ⟨B,hB,hcover⟩ := cover S G tiny hS hG htiny
    refine ⟨B,hB,?_⟩
    intro j u hj1 hj2 hu1 hu2 hnot
    obtain ⟨p,hp,hgood⟩ := hcover j u hj1 hj2 hu1 hu2 hnot
    exact ⟨_,fsFamilyTapes_mem n k m P p hp,hgood⟩

end LSZTightCycles.GeneralCycle
