module

public import problems.mstd_interior_blocks.lean.Repetition

@[expose] public section

open Finset
open scoped Pointwise
namespace InteriorBlocks

/-- Repeating an arbitrary positive-gap block, written in coordinates relative
to the beginning of that block. `P` holds the offsets before its terminal point;
`L` and `R` are the fixed left and right fringe, with `R` including the terminal point's offset zero. -/
def repeated (d : ℤ) (L P R : Finset ℤ) (n : ℕ) : Finset ℤ :=
  L ∪ (P.biUnion (fun p=>prog d p 0 ((n:ℤ)-1))) ∪ (R.image (fun r=>r+d*(n:ℤ)))

def defect (A : Finset ℤ) : ℤ := ((A+A).card:ℤ)-(A-A).card

/-- Explicit encoding of a fringe/period/fringe union as a finite union of progressions. -/
theorem repeated_event_affine (d : ℤ) (hd : 0<d) (L P R : Finset ℤ) :
  EventAffine (fun n=>defect (repeated d L P R n)) := by
  classical
  let s : Finset (ℤ ⊕ (ℤ ⊕ ℤ)) := L.disjSum (P.disjSum R)
  let r : (ℤ ⊕ (ℤ ⊕ ℤ))→ℤ := Sum.elim id (Sum.elim id id)
  let l : (ℤ ⊕ (ℤ ⊕ ℤ))→ℕ→ℤ := Sum.elim (fun _ _=>0) (Sum.elim (fun _ _=>0) (fun _ n=>(n:ℤ)))
  let u : (ℤ ⊕ (ℤ ⊕ ℤ))→ℕ→ℤ := Sum.elim (fun _ _=>0) (Sum.elim (fun _ n=>(n:ℤ)-1) (fun _ n=>(n:ℤ)))
  have hl : ∀ i∈s,EventAffine (l i) := by
    rintro (a|a|a) hi <;> dsimp [l] <;> first | exact affine_const 0 | simpa using affine_base 1 0
  have hu : ∀ i∈s,EventAffine (u i) := by
    rintro (a|a|a) hi <;> dsimp [u] <;> first | exact affine_const 0 | simpa [sub_eq_add_neg] using affine_base 1 (-1) | simpa using affine_base 1 0
  have hnon : ∃ K : ℕ, ∀ n≥K,∀ i∈s,l i n≤u i n := by
    refine ⟨1,fun n hn=>?_⟩
    rintro (a|a|a) hi <;> dsimp [l,u] <;> omega
  have heq (n : ℕ) : repeated d L P R n = s.biUnion (fun i=>prog d (r i) (l i n) (u i n)) := by
    ext x
    simp only [repeated,mem_union,mem_biUnion,mem_image, s, r,l,u, prog_mem]
    constructor
    · rintro ((hx|⟨p,hp,y,hy,hxy⟩)|⟨z,hz,hxy⟩)
      · refine ⟨Sum.inl x,by simpa using hx,0,by simp,by simp⟩
      · refine ⟨Sum.inr (Sum.inl p),by simpa using hp,y,hy,hxy⟩
      · refine ⟨Sum.inr (Sum.inr z),by simpa using hz,(n:ℤ),by simp,hxy⟩
    · rintro ⟨(a|a|a),hi,y,hy,hxy⟩
      · simp at hi hy hxy
        have hy0 : y=0 := by omega
        subst y
        simp at hxy
        exact Or.inl (Or.inl (hxy ▸ hi))
      · exact Or.inl (Or.inr ⟨a,by simpa using hi,y,hy,hxy⟩)
      · simp at hi hy hxy
        exact Or.inr ⟨a,hi,by simpa [hy] using hxy⟩
  exact affine_congr ⟨0,fun n _=>by rw [heq]; rfl⟩ (affine_prog_defect s d hd r l u hl hu hnon)

/-- The eventual sign of an affine integer function is determined by the
lexicographic sign of its slope and intercept. -/
theorem affine_eventual_positive_iff {a b : ℤ} {K : ℕ} {f : ℕ→ℤ}
    (hf : ∀ n≥K,f n=a*(n:ℤ)+b) :
    (∃ N,∀ n≥N,0<f n) ↔ 0<a ∨ (a=0 ∧ 0<b) := by
  constructor
  · rintro ⟨N,hN⟩
    by_cases ha : 0<a
    · exact Or.inl ha
    by_cases haz : a=0
    · exact Or.inr ⟨haz,by simpa [hf (max K N) (le_max_left _ _),haz] using hN (max K N) (le_max_right _ _)⟩
    have han : a≤ -1 := by omega
    let n := max (max K N) (Int.natAbs b+1)
    have hk : K≤n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn : N≤n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hna : Int.natAbs b+1≤n := le_max_right _ _
    have hna' : (Int.natAbs b:ℤ)+1≤n := by exact_mod_cast hna
    have hb : b≤(Int.natAbs b:ℤ) := Int.le_natAbs
    have hp := hN n hn
    rw [hf n hk] at hp
    have hnn : 0≤(n:ℤ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right han hnn]
  · rintro (ha|⟨ha,hb⟩)
    · let N := max K (Int.natAbs b+1)
      refine ⟨N,fun n hn=>?_⟩
      have hk : K≤n := le_trans (le_max_left _ _) hn
      have hna : Int.natAbs b+1≤n := le_trans (le_max_right _ _) hn
      have hna' : (Int.natAbs b:ℤ)+1≤n := by exact_mod_cast hna
      have hb : -b≤(Int.natAbs b:ℤ) := by
        have q : -b ≤ (Int.natAbs (-b):ℤ) := Int.le_natAbs
        rwa [Int.natAbs_neg] at q
      rw [hf n hk]
      have ha' : 1≤a := by omega
      have hnn : 0≤(n:ℤ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right ha' hnn]
    · exact ⟨K,fun n hn=>by simpa [hf n hn,ha] using hb⟩

/-- Complete criterion for whether repeating a period gives eventually MSTD sets. -/
theorem interior_block_criterion (d : ℤ) (hd : 0<d) (L P R : Finset ℤ) :
    ∃ a b : ℤ, ∃ K : ℕ, (∀ n≥K,defect (repeated d L P R n)=a*(n:ℤ)+b) ∧
    ((∃ N : ℕ,∀ n≥N,0<defect (repeated d L P R n)) ↔ 0<a ∨ (a=0∧0<b)) := by
  obtain ⟨a,b,K,h⟩:=repeated_event_affine d hd L P R
  exact ⟨a,b,K,h,affine_eventual_positive_iff h⟩

end InteriorBlocks
