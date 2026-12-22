module

public import problems.mstd_interior_blocks.lean.InteriorCriterion
public import problems.mstd_interior_blocks.lean.ProgressionSlope
public import problems.mstd_interior_blocks.lean.Symmetry

@[expose] public section

open Finset
open scoped Pointwise
namespace InteriorBlocks

abbrev Tag := ℤ ⊕ (ℤ ⊕ ℤ)
def tags (L P R : Finset ℤ) : Finset Tag := L.disjSum (P.disjSum R)
def base : Tag→ℤ := Sum.elim id (Sum.elim id id)
def loS : Tag→ℤ := Sum.elim (fun _=>0) (Sum.elim (fun _=>0) (fun _=>1))
def hiS : Tag→ℤ := Sum.elim (fun _=>0) (Sum.elim (fun _=>1) (fun _=>1))
def loF (i : Tag) (n : ℕ) : ℤ := loS i*n
def hiF (i : Tag) (n : ℕ) : ℤ := match i with
  | .inl _ => 0
  | .inr (.inl _) => (n:ℤ)-1
  | .inr (.inr _) => (n:ℤ)

/-- Canonical cells of the sum/difference set, with normalized residue and period index. -/
def plusCells (d : ℤ) (L P R : Finset ℤ) : Finset (ℤ×ℤ) :=
  ((tags L P R) ×ˢ (tags L P R)).biUnion fun ij =>
    (Icc (loS ij.1+loS ij.2) (hiS ij.1+hiS ij.2-1)).image
      (fun t=>((base ij.1+base ij.2)%d,t))
def minusCells (d : ℤ) (L P R : Finset ℤ) : Finset (ℤ×ℤ) :=
  ((tags L P R) ×ˢ (tags L P R)).biUnion fun ij =>
    (Icc (loS ij.1-hiS ij.2) (hiS ij.1-loS ij.2-1)).image
      (fun t=>((base ij.1-base ij.2)%d,t))

theorem repeated_eq_tag_union (d : ℤ) (L P R : Finset ℤ) (n : ℕ) :
    repeated d L P R n=(tags L P R).biUnion (fun i=>prog d (base i) (loF i n) (hiF i n)) := by
  ext x
  simp only [repeated,mem_union,mem_biUnion,mem_image,tags,base,loF,hiF,prog_mem]
  constructor
  · rintro ((hx|⟨p,hp,y,hy,hxy⟩)|⟨z,hz,hxy⟩)
    · exact ⟨Sum.inl x,by simpa using hx,0,by simp [loS],by simp⟩
    · exact ⟨Sum.inr (Sum.inl p),by simpa using hp,y,by simpa [loS] using hy,hxy⟩
    · exact ⟨Sum.inr (Sum.inr z),by simpa using hz,(n:ℤ),by simp [loS],hxy⟩
  · rintro ⟨(a|a|a),hi,y,hy,hxy⟩
    · simp [loS] at hi hy hxy
      have hy0 : y=0 := by omega
      subst y; simp at hxy
      exact Or.inl (Or.inl (hxy ▸ hi))
    · exact Or.inl (Or.inr ⟨a,by simpa using hi,y,by simpa [loS] using hy,hxy⟩)
    · simp [loS] at hi hy hxy
      have hy0 : y=(n:ℤ) := by omega
      exact Or.inr ⟨a,hi,by simpa [hy0] using hxy⟩

theorem cell_card_image {d : ℤ} (hd : 0<d) (s : Finset (ℤ×ℤ))
    (h : ∀ x∈s,0≤x.1∧x.1<d) :
    (s.image (fun x=>x.1+d*x.2)).card=s.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hx' := h x hx; have hy' := h y hy
  have hxmod : (x.1+d*x.2)%d=x.1 := by
    simp [Int.add_emod,Int.emod_eq_of_lt hx'.1 hx'.2]
  have hymod : (y.1+d*y.2)%d=y.1 := by
    simp [Int.add_emod,Int.emod_eq_of_lt hy'.1 hy'.2]
  have hxy : x.1=y.1 := hxmod.symm.trans (congrArg (fun z:ℤ=>z%d) he |>.trans hymod)
  have h2 : d*x.2=d*y.2 := by linarith [he,hxy]
  exact Prod.ext hxy (mul_left_cancel₀ (ne_of_gt hd) h2)

theorem plus_cell_slope (d : ℤ) (hd : 0<d) (L P R : Finset ℤ) :
    HasSlope ((plusCells d L P R).card:ℤ) (fun n=>(((repeated d L P R n)+(repeated d L P R n)).card:ℤ)) := by
  let s := tags L P R
  have hl (i : Tag) : HasSlope (loS i) (loF i) := by
    exact ⟨0,0,fun n _=>by simp [loF]⟩
  have hu (i : Tag) : HasSlope (hiS i) (hiF i) := by
    rcases i with a|a|a
    · exact ⟨0,0,by simp [hiF,hiS]⟩
    · exact ⟨-1,0,by simp [hiF,hiS,sub_eq_add_neg]⟩
    · exact ⟨0,0,by simp [hiF,hiS]⟩
  have hs := slope_prog_union (s×ˢs) d hd (fun ij=>base ij.1+base ij.2)
    (fun ij=>loS ij.1+loS ij.2) (fun ij=>hiS ij.1+hiS ij.2)
    (fun ij n=>loF ij.1 n+loF ij.2 n) (fun ij n=>hiF ij.1 n+hiF ij.2 n)
    (fun ij _=>slope_add (hl ij.1) (hl ij.2)) (fun ij _=>slope_add (hu ij.1) (hu ij.2))
  have hcard : (plusCells d L P R).card =
      ((s×ˢs).biUnion (fun ij=>prog d ((base ij.1+base ij.2)%d) (loS ij.1+loS ij.2) (hiS ij.1+hiS ij.2-1))).card := by
    have heq : (plusCells d L P R).image (fun x=>x.1+d*x.2)= (s×ˢs).biUnion (fun ij=>prog d ((base ij.1+base ij.2)%d) (loS ij.1+loS ij.2) (hiS ij.1+hiS ij.2-1)) := by
      ext x; simp only [plusCells,s,mem_image,mem_biUnion,prog_mem]
      constructor
      · rintro ⟨v,⟨i,hi,t,ht,rfl⟩,rfl⟩; exact ⟨i,hi,t,ht,rfl⟩
      · rintro ⟨i,hi,t,ht,rfl⟩; exact ⟨_,⟨i,hi,t,ht,rfl⟩,rfl⟩
    rw [←heq,cell_card_image hd]
    rintro x hx
    obtain ⟨i,hi,hm⟩:=mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hm
    exact ⟨Int.emod_nonneg _ (ne_of_gt hd),Int.emod_lt_of_pos _ hd⟩
  rw [hcard]
  apply slope_congr _ hs
  refine ⟨1,fun n hn=>?_⟩
  rw [repeated_eq_tag_union,add_union_prog]
  intro i hi; rcases i with a|a|a <;> simp [loF,hiF,loS]; omega

theorem minus_cell_slope (d : ℤ) (hd : 0<d) (L P R : Finset ℤ) :
    HasSlope ((minusCells d L P R).card:ℤ) (fun n=>(((repeated d L P R n)-(repeated d L P R n)).card:ℤ)) := by
  let s := tags L P R
  have hl (i : Tag) : HasSlope (loS i) (loF i) := by
    exact ⟨0,0,fun n _=>by simp [loF]⟩
  have hu (i : Tag) : HasSlope (hiS i) (hiF i) := by
    rcases i with a|a|a
    · exact ⟨0,0,by simp [hiF,hiS]⟩
    · exact ⟨-1,0,by simp [hiF,hiS,sub_eq_add_neg]⟩
    · exact ⟨0,0,by simp [hiF,hiS]⟩
  have hs := slope_prog_union (s×ˢs) d hd (fun ij=>base ij.1-base ij.2)
    (fun ij=>loS ij.1-hiS ij.2) (fun ij=>hiS ij.1-loS ij.2)
    (fun ij n=>loF ij.1 n-hiF ij.2 n) (fun ij n=>hiF ij.1 n-loF ij.2 n)
    (fun ij _=>slope_sub (hl ij.1) (hu ij.2)) (fun ij _=>slope_sub (hu ij.1) (hl ij.2))
  have hcard : (minusCells d L P R).card =
      ((s×ˢs).biUnion (fun ij=>prog d ((base ij.1-base ij.2)%d) (loS ij.1-hiS ij.2) (hiS ij.1-loS ij.2-1))).card := by
    have heq : (minusCells d L P R).image (fun x=>x.1+d*x.2)= (s×ˢs).biUnion (fun ij=>prog d ((base ij.1-base ij.2)%d) (loS ij.1-hiS ij.2) (hiS ij.1-loS ij.2-1)) := by
      ext x; simp only [minusCells,s,mem_image,mem_biUnion,prog_mem]
      constructor
      · rintro ⟨v,⟨i,hi,t,ht,rfl⟩,rfl⟩; exact ⟨i,hi,t,ht,rfl⟩
      · rintro ⟨i,hi,t,ht,rfl⟩; exact ⟨_,⟨i,hi,t,ht,rfl⟩,rfl⟩
    rw [←heq,cell_card_image hd]
    rintro x hx
    obtain ⟨i,hi,hm⟩:=mem_biUnion.mp hx
    obtain ⟨t,ht,rfl⟩:=mem_image.mp hm
    exact ⟨Int.emod_nonneg _ (ne_of_gt hd),Int.emod_lt_of_pos _ hd⟩
  rw [hcard]
  apply slope_congr _ hs
  refine ⟨1,fun n hn=>?_⟩
  rw [repeated_eq_tag_union,sub_union_prog]
  intro i hi; rcases i with a|a|a <;> simp [loF,hiF,loS]; omega

end InteriorBlocks
