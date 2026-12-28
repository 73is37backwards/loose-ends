module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCWordArguments
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle
open Finset

def fsRankOf (k : ℕ) (rev : Bool) (i : Fin k) : ℕ :=
  if rev then k-i.val else i.val+1

theorem fsRankOf_bounds {k : ℕ} (rev : Bool) (i : Fin k) :
    1≤fsRankOf k rev i ∧ fsRankOf k rev i≤k := by
  have H := i.isLt
  cases rev <;> simp [fsRankOf]
  omega

theorem fsRankOf_coord {k : ℕ} (hk : 3≤k) (rev : Bool) (i : Fin k) :
    ocoord k hk rev (fsRankOf k rev i)=i := by
  apply Fin.ext
  have H := i.isLt
  cases rev
  · simp only [fsRankOf, Bool.false_eq_true, ite_false, ocoord]
    exact (coord_val k hk (by omega) (by omega)).trans (by omega)
  · simp only [fsRankOf, ite_true, ocoord]
    rw [coord_val k hk (by omega) (by omega)]
    omega

theorem fsRankOf_inj {k : ℕ} (hk : 3≤k) (rev : Bool) :
    Function.Injective (fsRankOf k rev) := by
  intro i j h
  have H := congrArg (ocoord k hk rev) h
  simpa only [fsRankOf_coord] using H

theorem fsRankOf_ocoord {k : ℕ} (hk : 3≤k) (rev : Bool) {j : ℕ}
    (hj1 : 1≤j) (hj2 : j≤k) : fsRankOf k rev (ocoord k hk rev j)=j := by
  have H := fsRankOf_coord hk rev (ocoord k hk rev j)
  have Hb := fsRankOf_bounds rev (ocoord k hk rev j)
  exact ocoord_inj k hk rev Hb.1 Hb.2 hj1 hj2 H

def fsRanks {k : ℕ} (rev : Bool) (S : Finset (Fin k)) : Finset ℕ :=
  S.image (fsRankOf k rev)

theorem fsRanks_card {k : ℕ} (hk : 3≤k) (rev : Bool) (S : Finset (Fin k)) :
    (fsRanks rev S).card=S.card := by
  unfold fsRanks
  exact Finset.card_image_of_injective _ (fsRankOf_inj hk rev)

theorem fsRanks_mem {k : ℕ} (hk : 3≤k) (rev : Bool) (S : Finset (Fin k))
    {j : ℕ} (hj1 : 1≤j) (hj2 : j≤k) :
    j∈fsRanks rev S ↔ ocoord k hk rev j ∈ S := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rw [←he,fsRankOf_coord]
    exact hi
  · intro hi
    exact Finset.mem_image.mpr ⟨_,hi,fsRankOf_ocoord hk rev hj1 hj2⟩

theorem fsRanks_compl {k : ℕ} (hk : 3≤k) (rev : Bool) (G : Finset (Fin k)) :
    (Finset.Icc 1 k \ fsRanks rev G).card = (univ\G).card := by
  have H : Finset.Icc 1 k \ fsRanks rev G = fsRanks rev (univ\G) := by
    ext j
    constructor
    · intro h
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
      apply (fsRanks_mem hk rev (univ\G) h1 h2).mpr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi=>hn
        ((fsRanks_mem hk rev G h1 h2).mpr hi)⟩
    · intro h
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      subst j
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (fsRankOf_bounds rev i),?_⟩
      intro hG
      have H := (fsRanks_mem hk rev G (fsRankOf_bounds rev i).1 (fsRankOf_bounds rev i).2).mp hG
      rw [fsRankOf_coord hk rev] at H
      exact (Finset.mem_sdiff.mp hi).2 H
  rw [H,fsRanks_card hk rev]

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def fsOverlapSet (K : Finset (Tuple k C)) (i : Fin k) : Finset (Fin k) := by
  classical
  exact univ.filter (fun j=>¬Disjoint (projection K i) (projection K j))

omit [Fintype C] in
theorem fsOverlapSet_mem (K : Finset (Tuple k C)) (i j : Fin k) :
    j∈fsOverlapSet K i ↔ ¬Disjoint (projection K i) (projection K j) := by
  classical
  simp [fsOverlapSet]

omit [Fintype C] in
theorem fsOverlap_product_bound (hk : 3≤k) (K : Finset (Tuple k C)) (B : Finset (ℕ×ℕ))
    (hbad : ∀ j u,1≤j→j≤k→1≤u→u≤k→Overlap k hk false K k j →
      Overlap k hk false K 1 u → (j,u)∈B) :
    (fsOverlapSet K (ocoord k hk false k)).card *
      (fsOverlapSet K (ocoord k hk false 1)).card ≤ B.card := by
  classical
  let L := fsOverlapSet K (ocoord k hk false k)
  let R := fsOverlapSet K (ocoord k hk false 1)
  let f : Fin k×Fin k→ℕ×ℕ := fun p=>(fsRankOf k false p.1,fsRankOf k false p.2)
  have hinj : Function.Injective f := by
    intro p q he
    apply Prod.ext
    · exact fsRankOf_inj hk false (congrArg Prod.fst he)
    · exact fsRankOf_inj hk false (congrArg Prod.snd he)
  have hsub : (L.product R).image f⊆B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hL,hR⟩ := Finset.mem_product.mp hp
    have H1 := (fsOverlapSet_mem K _ _).mp hL
    have H2 := (fsOverlapSet_mem K _ _).mp hR
    have H3 : Overlap k hk false K k (fsRankOf k false p.1) :=
      overlap_iff_not_disjoint.mpr (by rw [fsRankOf_coord]; exact H1)
    have H4 : Overlap k hk false K 1 (fsRankOf k false p.2) :=
      overlap_iff_not_disjoint.mpr (by rw [fsRankOf_coord]; exact H2)
    exact hbad _ _ (fsRankOf_bounds false p.1).1 (fsRankOf_bounds false p.1).2
      (fsRankOf_bounds false p.2).1 (fsRankOf_bounds false p.2).2 H3 H4
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at H
  change (L ×ˢ R).card ≤ B.card at H
  rw [Finset.card_product] at H
  exact H

omit [Fintype C] in
theorem fsJcard_large {b : ℕ} (hs : fsSlab b k) (hk : 3≤k)
    (K : Finset (Tuple k C)) (B : Finset (ℕ×ℕ))
    (hBcard : 10^26*B.card≤k*k)
    (hbad : ∀ j u,1≤j→j≤k→1≤u→u≤k→Overlap k hk false K k j →
      Overlap k hk false K 1 u → (j,u)∈B) :
    ∃ rev : Bool, ∃ J : Finset (Fin k),
      ocoord k hk rev k∉J ∧
      (1-1/1000000000000:ℝ)*(k:ℝ)≤(J.card:ℝ) ∧
      ∀ i∈J,Disjoint (projection K i) (projection K (ocoord k hk rev k)) := by
  classical
  let L := fsOverlapSet K (ocoord k hk false k)
  let R := fsOverlapSet K (ocoord k hk false 1)
  have Hprod : 10^26*(L.card*R.card)≤k*k :=
    (Nat.mul_le_mul_left _ (fsOverlap_product_bound hk K B hbad)).trans hBcard
  have hsmall : ∃ rev : Bool, 10^13*(fsOverlapSet K (ocoord k hk rev k)).card≤k := by
    by_cases h : 10^13*L.card≤k
    · exact ⟨false,h⟩
    · have hR : 10^13*R.card≤k := by
        by_contra! hR
        have hL : k<10^13*L.card := Nat.lt_of_not_ge h
        have H1 : k*k < (10^13*L.card)*(10^13*R.card) := calc
          _ < k*(10^13*R.card) := Nat.mul_lt_mul_of_pos_left hR (by omega)
          _ < _ := Nat.mul_lt_mul_of_pos_right hL (by omega)
        have he : (10^13*L.card)*(10^13*R.card)=10^26*(L.card*R.card) := by ring
        rw [he] at H1
        exact (not_lt_of_ge Hprod) H1
      refine ⟨true,?_⟩
      have he : ocoord k hk true k=ocoord k hk false 1 := by
        change coord k hk (k+1-k)=coord k hk 1
        congr 1; omega
      rw [he]
      exact hR
  obtain ⟨rev,hr⟩ := hsmall
  let last := ocoord k hk rev k
  let bad := fsOverlapSet K last
  let J := (univ : Finset (Fin k)).erase last \ bad
  have hlast : last∉J := by simp [J]
  have hsep : ∀ i∈J,Disjoint (projection K i) (projection K last) := by
    intro i hi
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 ((fsOverlapSet_mem K last i).mpr (fun H=>h H.symm))
  have hcount : k≤1+J.card+bad.card := by
    have hs : (univ : Finset (Fin k)) ⊆ insert last (J∪bad) := by
      intro i _
      by_cases he : i=last
      · exact Finset.mem_insert.mpr (Or.inl he)
      · apply Finset.mem_insert.mpr
        right
        by_cases hb : i∈bad
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,hb⟩)
    have H := Finset.card_le_card hs
    rw [Finset.card_univ,Fintype.card_fin] at H
    have H1 := Finset.card_insert_le last (J∪bad)
    have H2 := Finset.card_union_le J bad
    omega
  have hkHuge : 1000000000000000≤k := by
    calc
      _ ≤ (2:ℕ)^50 := by norm_num
      _ ≤ 2^(120*b) := pow_le_pow_right' (by norm_num) (by have := hs.1; omega)
      _ ≤ k := hs.2.1
  have hR : (10:ℝ)^13*(bad.card:ℝ)≤(k:ℝ) := by exact_mod_cast hr
  have hC : (k:ℝ)≤1+(J.card:ℝ)+(bad.card:ℝ) := by exact_mod_cast hcount
  have hkR : (1000000000000000:ℝ)≤k := by exact_mod_cast hkHuge
  refine ⟨rev,J,hlast,?_,hsep⟩
  norm_num at hR
  linarith

end LSZTightCycles.GeneralCycle
