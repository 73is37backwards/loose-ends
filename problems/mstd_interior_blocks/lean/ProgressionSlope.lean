module

public import problems.mstd_interior_blocks.lean.Progressions
public import problems.mstd_interior_blocks.lean.Slope

@[expose] public section

namespace InteriorBlocks
open Finset

theorem slope_const (b : ℤ) : HasSlope 0 (fun _ => b) := by simpa using slope_base 0 b

theorem slope_prog_same_residue {ι : Type*} (s : Finset ι) (d c : ℤ) (hd : 0<d)
    (a b : ι→ℤ) (l u : ι → ℕ → ℤ)
    (hl : ∀ i∈s, HasSlope (a i) (l i)) (hu : ∀ i∈s, HasSlope (b i) (u i)) :
    HasSlope ((s.biUnion (fun i=>prog d c (a i) (b i-1))).card:ℤ)
      (fun n => ((s.biUnion (fun i=>prog d c (l i n) (u i n))).card:ℤ)) := by
  classical
  have heq (l' u' : ι → ℤ) :
      (s.biUnion (fun i=>prog d c (l' i) (u' i))).card =
      (s.biUnion (fun i=>Icc (l' i) (u' i))).card := by
    have hh : s.biUnion (fun i=>prog d c (l' i) (u' i)) =
      (s.biUnion (fun i=>Icc (l' i) (u' i))).image (fun x=>c+d*x) := by
      ext x; simp only [mem_biUnion,prog_mem,mem_image]
      constructor
      · rintro ⟨i,hi,y,hy,hxy⟩; exact ⟨y,⟨i,hi,hy⟩,hxy⟩
      · rintro ⟨y,⟨i,hi,hy⟩,hxy⟩; exact ⟨i,hi,y,hy,hxy⟩
    rw [hh, card_image_of_injective]
    intro x y he; dsimp at he
    have h : d*x = d*y := by omega
    exact mul_left_cancel₀ (ne_of_gt hd) h
  rw [heq]
  apply slope_congr _ (slope_union_card s a b l u hl hu)
  exact ⟨0,fun n _=>by rw [heq]⟩

/-- Slope cells may be represented as progressions with canonical residue
representatives: shifting endpoints by fixed integers does not affect slopes. -/
theorem slope_prog_union {ι : Type*} (s : Finset ι) (d : ℤ) (hd : 0<d)
    (r a b : ι→ℤ) (l u : ι→ℕ→ℤ)
    (hl : ∀ i∈s, HasSlope (a i) (l i)) (hu : ∀ i∈s, HasSlope (b i) (u i)) :
    HasSlope ((s.biUnion (fun i=>prog d (r i%d) (a i) (b i-1))).card:ℤ)
      (fun n => ((s.biUnion (fun i=>prog d (r i) (l i n) (u i n))).card:ℤ)) := by
  classical
  let C := s.image (fun i=>r i%d)
  let fibers := fun c=>s.filter (fun i=>r i%d=c)
  let G := fun c n => (fibers c).biUnion (fun i=>prog d (r i) (l i n) (u i n))
  let H := fun c => (fibers c).biUnion (fun i=>prog d c (a i) (b i-1))
  have hG : ∀ c ∈ C, HasSlope ((H c).card:ℤ) (fun n => ((G c n).card:ℤ)) := by
    intro c _
    apply slope_congr _ (slope_prog_same_residue (fibers c) d c hd a b
      (fun i n=>l i n+r i/d) (fun i n=>u i n+r i/d)
      (fun i hi=>by simpa using slope_add (hl i (mem_filter.mp hi).1) (slope_const (r i/d)))
      (fun i hi=>by simpa using slope_add (hu i (mem_filter.mp hi).1) (slope_const (r i/d))))
    refine ⟨0,fun n _=>?_⟩
    have heq : G c n = (fibers c).biUnion (fun i=>prog d c (l i n+r i/d) (u i n+r i/d)) := by
      ext x
      simp only [G,mem_biUnion]
      constructor <;> rintro ⟨i,hi,hx⟩ <;> refine ⟨i,hi,?_⟩
      · rw [prog_shift hd, (mem_filter.mp hi).2] at hx
        exact hx
      · rw [prog_shift hd, (mem_filter.mp hi).2]
        exact hx
    rw [heq]
  have hH : s.biUnion (fun i=>prog d (r i%d) (a i) (b i-1))=C.biUnion H := by
    ext x; simp only [C,H,fibers,mem_biUnion,mem_filter,mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩; exact ⟨r i%d,⟨i,hi,rfl⟩,i,⟨hi,rfl⟩,hx⟩
    · rintro ⟨c,_,i,⟨hi,hic⟩,hx⟩; exact ⟨i,hi,by rw [hic]; exact hx⟩
  have hHcard : ((C.biUnion H).card:ℤ) = ∑ c ∈ C, ((H c).card:ℤ) := by
    rw [card_biUnion]
    · simp
    · intro c hc e he hne
      apply disjoint_left.mpr
      intro x hxc hxe
      obtain ⟨i,hi,hix⟩:=mem_biUnion.mp hxc
      obtain ⟨j,hj,hjx⟩:=mem_biUnion.mp hxe
      have hc' : c%d=c := by obtain ⟨v,hv,rfl⟩:=mem_image.mp hc; exact Int.emod_emod _ _
      have he' : e%d=e := by obtain ⟨v,hv,rfl⟩:=mem_image.mp he; exact Int.emod_emod _ _
      have hh := (prog_mod hix).symm.trans (prog_mod hjx)
      exact hne (by simpa only [hc',he'] using hh)
  rw [hH,hHcard]
  apply slope_congr _ (slope_sum C (fun c=>((H c).card:ℤ)) (fun c n=>((G c n).card:ℤ)) hG)
  refine ⟨0,fun n _=>?_⟩
  have heq : s.biUnion (fun i=>prog d (r i) (l i n) (u i n))=C.biUnion (fun c=>G c n) := by
    ext x; simp only [C,G,fibers,mem_biUnion,mem_filter,mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩; exact ⟨r i%d,⟨i,hi,rfl⟩,i,⟨hi,rfl⟩,hx⟩
    · rintro ⟨c,_,i,⟨hi,_⟩,hx⟩; exact ⟨i,hi,hx⟩
  rw [heq,card_biUnion]
  · simp
  · intro c _ e _ hne
    apply disjoint_left.mpr
    intro x hxc hxe
    obtain ⟨i,hi,hix⟩:=mem_biUnion.mp hxc
    obtain ⟨j,hj,hjx⟩:=mem_biUnion.mp hxe
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    exact hne (hi'.symm.trans ((prog_mod hix).symm.trans ((prog_mod hjx).trans hj')))

end InteriorBlocks
