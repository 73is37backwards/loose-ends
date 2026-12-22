module

public import problems.mstd_interior_blocks.lean.AffineIntervals
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

open Finset
open scoped Pointwise
namespace InteriorBlocks

/-- Integer progression with a fixed positive step. -/
def prog (d r l u : ℤ) : Finset ℤ := (Icc l u).image (fun x=>r+d*x)

theorem prog_mem {d r l u x : ℤ} : x∈prog d r l u ↔ ∃ y∈Icc l u, r+d*y=x := by
  simp [prog]

theorem prog_mod {d r l u x : ℤ} (h : x∈prog d r l u) : x%d=r%d := by
  obtain ⟨y,hy,rfl⟩ := prog_mem.mp h
  simp [Int.add_emod]

theorem prog_shift {d r l u : ℤ} (_hd : 0<d) :
  prog d r l u=prog d (r%d) (l+r/d) (u+r/d) := by
  ext x
  constructor
  · intro hx; obtain ⟨y,hy,hyx⟩:=prog_mem.mp hx
    refine prog_mem.mpr ⟨y+r/d,?_,?_⟩
    · simp only [mem_Icc] at *; omega
    · have h := Int.emod_add_mul_ediv r d
      linarith [show d*(y+r/d)=d*y+d*(r/d) by ring]
  · intro hx; obtain ⟨y,hy,hyx⟩:=prog_mem.mp hx
    refine prog_mem.mpr ⟨y-r/d,?_,?_⟩
    · simp only [mem_Icc] at *; omega
    · have h := Int.emod_add_mul_ediv r d
      linarith [show d*(y-r/d)=d*y-d*(r/d) by ring]

theorem affine_prog_same_residue {ι : Type*} (s : Finset ι) (d c : ℤ) (hd : 0<d)
    (l u : ι → ℕ → ℤ) (hl : ∀ i∈s, EventAffine (l i)) (hu : ∀ i∈s, EventAffine (u i)) :
    EventAffine (fun n => ((s.biUnion (fun i=>prog d c (l i n) (u i n))).card:ℤ)) := by
  classical
  apply affine_congr _ (affine_union_card s l u hl hu)
  refine ⟨0,fun n _=>?_⟩
  have heq : s.biUnion (fun i=>prog d c (l i n) (u i n)) =
      (s.biUnion (fun i=>Icc (l i n) (u i n))).image (fun x=>c+d*x) := by
    ext x; simp only [mem_biUnion,prog_mem,mem_image]
    constructor
    · rintro ⟨i,hi,y,hy,hxy⟩; exact ⟨y,⟨i,hi,hy⟩,hxy⟩
    · rintro ⟨y,⟨i,hi,hy⟩,hxy⟩; exact ⟨i,hi,y,hy,hxy⟩
  rw [heq, card_image_of_injective]
  intro x y he; dsimp at he
  have h : d*x = d*y := by omega
  exact mul_left_cancel₀ (ne_of_gt hd) h

theorem affine_prog_union {ι : Type*} (s : Finset ι) (d : ℤ) (hd : 0<d) (r : ι→ℤ)
    (l u : ι→ℕ→ℤ) (hl : ∀ i∈s, EventAffine (l i)) (hu : ∀ i∈s, EventAffine (u i)) :
    EventAffine (fun n => ((s.biUnion (fun i=>prog d (r i) (l i n) (u i n))).card:ℤ)) := by
  classical
  let C := s.image (fun i=>r i%d)
  let fibers := fun c=>s.filter (fun i=>r i%d=c)
  let G := fun c n => (fibers c).biUnion (fun i=>prog d (r i) (l i n) (u i n))
  have hG : ∀ c ∈ C, EventAffine (fun n => ((G c n).card:ℤ)) := by
    intro c hc
    apply affine_congr _ (affine_prog_same_residue (fibers c) d c hd
      (fun i n=>l i n+r i/d) (fun i n=>u i n+r i/d)
      (fun i hi=>affine_add (hl i (mem_filter.mp hi).1) (affine_const _))
      (fun i hi=>affine_add (hu i (mem_filter.mp hi).1) (affine_const _)))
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
  apply affine_congr _ (affine_sum C (fun c n=>((G c n).card:ℤ)) hG)
  refine ⟨0,fun n _=>?_⟩
  have heq : s.biUnion (fun i=>prog d (r i) (l i n) (u i n))=C.biUnion (fun c=>G c n) := by
    ext x; simp only [C,G,fibers,mem_biUnion,mem_filter,mem_image]
    constructor
    · rintro ⟨i,hi,hx⟩; exact ⟨r i%d,⟨i,hi,rfl⟩,i,⟨hi,rfl⟩,hx⟩
    · rintro ⟨c,_,i,⟨hi,_⟩,hx⟩; exact ⟨i,hi,hx⟩
  rw [heq,card_biUnion]
  · simp
  · intro c hc e he hne
    apply disjoint_left.mpr
    intro x hxc hxe
    obtain ⟨i,hi,hix⟩:=mem_biUnion.mp hxc
    obtain ⟨j,hj,hjx⟩:=mem_biUnion.mp hxe
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    exact hne (hi'.symm.trans ((prog_mod hix).symm.trans ((prog_mod hjx).trans hj')))

end InteriorBlocks
