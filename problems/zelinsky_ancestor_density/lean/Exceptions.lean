module

public import problems.zelinsky_ancestor_density.lean.ConditionalLimit
public import problems.zelinsky_ancestor_density.lean.Kernel
public import problems.zelinsky_ancestor_density.lean.Count
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

open Finset
namespace ZelinskyAncestor
open ZelinskyPrimitive

theorem card_two_power_square (X : ℕ) (F : Finset ℕ)
    (hF : ∀ n∈F, 0 < n ∧ n ≤ X ∧ ∃ e v:ℕ, n=2^e*v^2) :
    F.card≤2*X.sqrt := by
  let S := (Icc 1 X.sqrt).image (fun w:ℕ=>w^2)
  let T := (Icc 1 X.sqrt).image (fun w:ℕ=>2*w^2)
  have hsub : F⊆S∪T := by
    intro n hn
    obtain ⟨hnp,hnX,e,v,rfl⟩ := hF n hn
    let w := 2^(e/2)*v
    have hw : 0 < w := by
      have hv : 0 < v := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h,zero_pow (by decide),mul_zero] at hnp
        omega
      dsimp [w]; positivity
    have he : e=e/2*2+e%2 := by omega
    have H : 2^e*v^2=2^(e%2)*w^2 := by
      dsimp [w]
      calc
        _ = 2^(e/2*2+e%2)*v^2 := by conv_lhs => rw [he]
        _ = _ := by rw [pow_add,pow_mul,mul_pow]; ring
    have hw2 : w^2 ≤ X := by
      have hp : 1≤2^(e%2) := Nat.one_le_pow _ _ (by decide)
      have h := H ▸ hnX
      nlinarith
    have hwI : w∈Icc 1 X.sqrt := mem_Icc.mpr ⟨hw,Nat.le_sqrt.mpr (by simpa [pow_two] using hw2)⟩
    rw [H,mem_union]
    rcases (show e%2=0 ∨ e%2=1 by omega) with hz|ho
    · left; simp only [hz,pow_zero,one_mul]; exact mem_image.mpr ⟨w,hwI,rfl⟩
    · right; simp only [ho,pow_one]; exact mem_image.mpr ⟨w,hwI,rfl⟩
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  calc
    _ ≤ (Icc 1 X.sqrt).card+(Icc 1 X.sqrt).card := add_le_add card_image_le card_image_le
    _ = _ := by simp; omega

/-- Bad part of the count: square kernel 1, high exponent of 2, or a large square divisor. -/
theorem split_bad (F : Finset ℕ) (X E B : ℕ) (hB:0 < B)
    (hF : ∀ n∈F, 0 < n ∧ n ≤ X)
    (good : ℕ→Prop) [DecidablePred good]
    (hclass : ∀ n∈F, good n ∨ (∃ e v:ℕ,n=2^e*v^2) ∨ (2^E∣n) ∨ (∃ v, B < v ∧ v^2∣n)) :
    (F.card:ℝ)≤((F.filter good).card:ℝ)+2*(X.sqrt:ℝ)+(X:ℝ)/2^E+(X:ℝ)/B := by
  classical
  let G := F.filter good
  let A := F.filter (fun n=>∃ e v:ℕ, n=2^e*v^2)
  let H := F.filter (fun n=>2^E∣n)
  let V := F.filter (fun n=>∃ v, B < v ∧ v^2∣n)
  have hsub : F⊆G∪A∪H∪V := by
    intro n hn
    rcases hclass n hn with hg|ha|hh|hv
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hg⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,ha⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hh⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hv⟩)
  have hcard : F.card≤G.card+A.card+H.card+V.card := by
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    have h := card_union_le (G∪A) H
    have h' := card_union_le G A
    omega
  have ha := card_two_power_square X A (by
    intro n hn
    exact ⟨(hF n (mem_filter.mp hn).1).1,(hF n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  have hh := card_of_dvd_le X (2^E) (by positivity) H (by
    intro n hn
    exact ⟨(hF n (mem_filter.mp hn).1).1,(hF n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  have hv := card_square_multiples X B hB V (by
    intro n hn
    exact ⟨(hF n (mem_filter.mp hn).1).1,(hF n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  have hc : (F.card:ℝ)≤(G.card:ℝ)+(A.card:ℝ)+(H.card:ℝ)+(V.card:ℝ) := by exact_mod_cast hcard
  have haR : (A.card:ℝ)≤2*(X.sqrt:ℝ) := by exact_mod_cast ha
  have hhR : (H.card:ℝ)≤(X:ℝ)/(2:ℝ)^E := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast ((Nat.mul_le_mul_right (2^E) hh).trans (Nat.div_mul_le_self X (2^E)))
  linarith
#print axioms split_bad
end ZelinskyAncestor
