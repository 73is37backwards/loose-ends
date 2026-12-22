module

public import problems.mstd_interior_blocks.lean.Progressions

@[expose] public section

open Finset
open scoped Pointwise
namespace InteriorBlocks

theorem prog_add {d r s l u a b : ℤ} (hlu : l≤u) (hab : a≤b) :
    prog d r l u + prog d s a b = prog d (r+s) (l+a) (u+b) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,hxy⟩:=mem_add.mp hx
    obtain ⟨v,hv,rfl⟩:=prog_mem.mp hy
    obtain ⟨w,hw,rfl⟩:=prog_mem.mp hz
    refine prog_mem.mpr ⟨v+w,?_,?_⟩
    · simp only [mem_Icc] at *; omega
    · linarith [show d*(v+w)=d*v+d*w by ring]
  · intro hx
    obtain ⟨z,hz,rfl⟩:=prog_mem.mp hx
    rw [mem_Icc] at hz
    let v := max l (z-b)
    let w := z-v
    have hv : v∈Icc l u := by simp only [mem_Icc,v]; omega
    have hw : w∈Icc a b := by simp only [mem_Icc,w,v]; omega
    refine mem_add.mpr ⟨r+d*v,prog_mem.mpr ⟨v,hv,rfl⟩,s+d*w,prog_mem.mpr ⟨w,hw,rfl⟩,?_⟩
    dsimp [w]; ring

theorem prog_sub {d r s l u a b : ℤ} (hlu : l≤u) (hab : a≤b) :
    prog d r l u - prog d s a b = prog d (r-s) (l-b) (u-a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,hxy⟩:=mem_sub.mp hx
    obtain ⟨v,hv,rfl⟩:=prog_mem.mp hy
    obtain ⟨w,hw,rfl⟩:=prog_mem.mp hz
    refine prog_mem.mpr ⟨v-w,?_,?_⟩
    · simp only [mem_Icc] at *; omega
    · linarith [show d*(v-w)=d*v-d*w by ring]
  · intro hx
    obtain ⟨z,hz,rfl⟩:=prog_mem.mp hx
    rw [mem_Icc] at hz
    let v := max l (z+a)
    let w := v-z
    have hv : v∈Icc l u := by simp only [mem_Icc,v]; omega
    have hw : w∈Icc a b := by simp only [mem_Icc,w,v]; omega
    refine mem_sub.mpr ⟨r+d*v,prog_mem.mpr ⟨v,hv,rfl⟩,s+d*w,prog_mem.mpr ⟨w,hw,rfl⟩,?_⟩
    dsimp [w]; ring

theorem add_union_prog {ι : Type*} (s : Finset ι) (d : ℤ) (r l u : ι→ℤ)
    (hlu : ∀ i∈s,l i≤u i) :
    (s.biUnion (fun i=>prog d (r i) (l i) (u i))) +
      (s.biUnion (fun i=>prog d (r i) (l i) (u i))) =
    (s ×ˢ s).biUnion (fun ij=>prog d (r ij.1+r ij.2) (l ij.1+l ij.2) (u ij.1+u ij.2)) := by
  classical
  ext x
  simp only [mem_add,mem_biUnion,mem_product]
  constructor
  · rintro ⟨y,⟨i,hi,hy⟩,z,⟨j,hj,hz⟩,rfl⟩
    refine ⟨(i,j),⟨hi,hj⟩,?_⟩
    rw [←prog_add (hlu i hi) (hlu j hj)]; exact add_mem_add hy hz
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,hx⟩
    rw [←prog_add (hlu i hi) (hlu j hj)] at hx
    obtain ⟨y,hy,z,hz,rfl⟩:= mem_add.mp hx
    exact ⟨y,⟨i,hi,hy⟩,z,⟨j,hj,hz⟩,rfl⟩

theorem sub_union_prog {ι : Type*} (s : Finset ι) (d : ℤ) (r l u : ι→ℤ)
    (hlu : ∀ i∈s,l i≤u i) :
    (s.biUnion (fun i=>prog d (r i) (l i) (u i))) -
      (s.biUnion (fun i=>prog d (r i) (l i) (u i))) =
    (s ×ˢ s).biUnion (fun ij=>prog d (r ij.1-r ij.2) (l ij.1-u ij.2) (u ij.1-l ij.2)) := by
  classical
  ext x
  simp only [mem_sub,mem_biUnion,mem_product]
  constructor
  · rintro ⟨y,⟨i,hi,hy⟩,z,⟨j,hj,hz⟩,rfl⟩
    refine ⟨(i,j),⟨hi,hj⟩,?_⟩
    rw [←prog_sub (hlu i hi) (hlu j hj)]; exact sub_mem_sub hy hz
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,hx⟩
    rw [←prog_sub (hlu i hi) (hlu j hj)] at hx
    obtain ⟨y,hy,z,hz,rfl⟩:= mem_sub.mp hx
    exact ⟨y,⟨i,hi,hy⟩,z,⟨j,hj,hz⟩,rfl⟩

/-- The actual sum/difference defect of any family of finite unions of
progressions with a common positive step and eventually affine nonempty endpoints is eventually affine. -/
theorem affine_prog_defect {ι : Type*} (s : Finset ι) (d : ℤ) (hd : 0<d) (r : ι→ℤ)
    (l u : ι→ℕ→ℤ) (hl : ∀ i∈s, EventAffine (l i)) (hu : ∀ i∈s, EventAffine (u i))
    (hnon : ∃ K : ℕ, ∀ n≥K, ∀ i∈s,l i n≤u i n) :
    EventAffine (fun n =>
      let A := s.biUnion (fun i=>prog d (r i) (l i n) (u i n))
      ((A+A).card:ℤ)-(A-A).card) := by
  classical
  have hsum := affine_prog_union (s ×ˢ s) d hd (fun ij=>r ij.1+r ij.2)
    (fun ij n=>l ij.1 n+l ij.2 n) (fun ij n=>u ij.1 n+u ij.2 n)
    (fun ij hij=>affine_add (hl _ (mem_product.mp hij).1) (hl _ (mem_product.mp hij).2))
    (fun ij hij=>affine_add (hu _ (mem_product.mp hij).1) (hu _ (mem_product.mp hij).2))
  have hsub := affine_prog_union (s ×ˢ s) d hd (fun ij=>r ij.1-r ij.2)
    (fun ij n=>l ij.1 n-u ij.2 n) (fun ij n=>u ij.1 n-l ij.2 n)
    (fun ij hij=>affine_sub (hl _ (mem_product.mp hij).1) (hu _ (mem_product.mp hij).2))
    (fun ij hij=>affine_sub (hu _ (mem_product.mp hij).1) (hl _ (mem_product.mp hij).2))
  obtain ⟨K,hK⟩:=hnon
  apply affine_congr _ (affine_sub hsum hsub)
  refine ⟨K,fun n hn=>?_⟩
  dsimp
  rw [add_union_prog s d r _ _ (hK n hn),sub_union_prog s d r _ _ (hK n hn)]

end InteriorBlocks
