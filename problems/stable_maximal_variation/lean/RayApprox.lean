module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section

set_option warningAsError true
open Set
noncomputable section
namespace StableMaximal

/-- Binning the accumulated variation gives a uniform, variation-nonincreasing
approximation, even if the original pointwise BV function has exceptional jumps. -/
theorem bv_finite_key_approx {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) {eps : ℝ} (hε : 0<eps) :
    ∃ (N : ℕ) (key : ℝ → ℕ) (c : ℕ → ℝ),
      Monotone key ∧ (∀ x, key x ≤ N) ∧ (∀ x, |c (key x)-f x| < eps) ∧
      eVariationOn (fun x => c (key x)) univ ≤ eVariationOn f univ := by
  classical
  let V := (eVariationOn f univ).toReal
  let a := fun x : ℝ => variationOnFromTo f univ 0 x
  have ha : Monotone a := by
    intro x y hxy
    exact variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn (mem_univ 0)
      (mem_univ x) (mem_univ y) hxy
  have hb (x : ℝ) : -V ≤ a x ∧ a x ≤ V := (abs_le.mp (variationOnFromTo.abs_le_eVariationOn hf))
  have hd {x y : ℝ} (hxy : x≤y) : |f y-f x|≤a y-a x :=
    variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn (mem_univ 0) (mem_univ x) (mem_univ y) hxy
  let q := fun x => (a x+V)/eps
  have hq0 (x : ℝ) : 0 ≤ q x := div_nonneg (by linarith [(hb x).1]) hε.le
  let key := fun x => ⌊q x⌋₊
  have hkey : Monotone key := by
    intro x y hxy; exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ha hxy]) hε.le)
  let pick := fun j : ℕ => if h : ∃x, key x=j then Classical.choose h else 0
  have hp (x : ℝ) : key (pick (key x))=key x := by
    have hh : ∃y, key y=key x := ⟨x,rfl⟩
    simp only [pick,dite_eq_left hh];exact Classical.choose_spec hh
  have hsel : Monotone (fun x => pick (key x)) := by
    intro x y hxy
    rcases (hkey hxy).lt_or_eq with h|h
    · by_contra! hbad
      have hh := hkey hbad.le
      rw [hp,hp] at hh
      omega
    · change pick (key x) ≤ pick (key y);rw [h]
  have hosc {x y : ℝ} (hc : key x=key y) : |f y-f x|<eps := by
    wlog hxy : x≤y generalizing x y
    · rw [abs_sub_comm]; exact this hc.symm (le_of_not_ge hxy)
    have h1 := Nat.floor_le (hq0 x)
    have h2 := Nat.lt_floor_add_one (q y)
    change q y < (key y : ℝ)+1 at h2
    rw [← hc] at h2
    have hs : q y < q x+1 := by linarith
    have hv : a y-a x<eps := by
      change (a y+V)/eps < (a x+V)/eps+1 at hs
      field_simp [hε.ne'] at hs;linarith
    exact (hd hxy).trans_lt hv
  refine ⟨⌊(2*V)/eps⌋₊,key,fun j => f (pick j),hkey,?_,?_,?_⟩
  · intro x; exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hb x).2]) hε.le)
  · intro x;exact hosc (hp x).symm
  · exact eVariationOn.comp_le_of_monotoneOn f _ (hsel.monotoneOn _) (mapsTo_univ _ _)

/-- Finite spans of indicators of upper sets. On the line their nontrivial indicators
are translated half-lines with a choice of endpoint. -/
inductive RaySpan : (ℝ → ℝ) → Prop
 | const (a : ℝ) : RaySpan (fun _ => a)
 | add (f : ℝ → ℝ) (hf : RaySpan f) (s : Set ℝ) (hs : IsUpperSet s)
       (c : ℝ) : RaySpan (fun x => f x + c*s.indicator (fun _ => (1:ℝ)) x)

theorem key_in_span (N : ℕ) {key : ℝ → ℕ} (hm : Monotone key) (c : ℕ → ℝ) :
    RaySpan (fun x => c (min N (key x))) := by
  classical
  induction N with
  | zero => simpa only [Nat.zero_min] using RaySpan.const (c 0)
  | succ N ih =>
    let s := {x : ℝ | N+1≤key x}
    have hs : IsUpperSet s := fun x y hxy hx => hx.trans (hm hxy)
    have ht := RaySpan.add _ ih s hs (c (N+1)-c N)
    convert ht using 1
    funext x
    by_cases h : N+1≤key x
    · rw [min_eq_left h,min_eq_left (by omega : N≤key x),Set.indicator_of_mem (show x∈s from h)]
      ring
    · rw [min_eq_right (by omega : key x≤N+1),min_eq_right (by omega : key x≤N),Set.indicator_of_notMem (show x∉s from h)]
      ring

theorem bv_ray_approx {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) {eps : ℝ} (hε : 0<eps) :
    ∃ g : ℝ → ℝ, RaySpan g ∧ (∀ x, |g x-f x|<eps) ∧ eVariationOn g univ≤eVariationOn f univ := by
  obtain ⟨N,key,c,hm,hb,hc,hv⟩ := bv_finite_key_approx hf hε
  refine ⟨fun x => c (key x),?_,hc,hv⟩
  simpa only [min_eq_right (hb _)] using key_in_span N hm c

end StableMaximal
