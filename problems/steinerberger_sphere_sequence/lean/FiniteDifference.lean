module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence
open Set Metric
open scoped ContDiff
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def fd (a : E) (f : E → F) (x : E) : F := f (x+a)-f x

def fdList : List E → (E → F) → E → F
  | [], f => f
  | a::L, f => fd a (fdList L f)

def stepSum (L : List E) : ℝ := (L.map norm).sum

def stepProd (L : List E) : ℝ := (L.map norm).prod

omit [NormedSpace ℝ E] in
lemma stepSum_nonneg (L : List E) : 0 ≤ stepSum L := by
  induction L with
  | nil => simp [stepSum]
  | cons a L ih => simpa [stepSum] using add_nonneg (norm_nonneg a) ih
omit [NormedSpace ℝ E] in
lemma stepProd_nonneg (L : List E) : 0 ≤ stepProd L := by
  induction L with
  | nil => simp [stepProd]
  | cons a L ih => simpa [stepProd] using mul_nonneg (norm_nonneg a) ih

omit [NormedSpace ℝ E] in
lemma closedBall_shift_subset {x y : E} {s t : ℝ} (h : dist y x ≤ t) :
    closedBall y s ⊆ closedBall x (t+s) := by
  intro z hz
  rw [mem_closedBall] at hz ⊢
  linarith only [dist_triangle z y x,h,hz]

lemma fdList_differentiable (L : List E) (f : E → F) (x : E)
    (hf : ∀ y ∈ closedBall x (stepSum L), DifferentiableAt ℝ f y) :
    DifferentiableAt ℝ (fdList L f) x := by
  induction L generalizing x with
  | nil => exact hf x (by simp [stepSum])
  | cons a L ih =>
    have h₀ : ∀ y ∈ closedBall x (stepSum L), DifferentiableAt ℝ f y := by
      intro y hy
      apply hf y
      rw [mem_closedBall] at hy ⊢
      simpa only [stepSum,List.map_cons,List.sum_cons] using le_trans hy (le_add_of_nonneg_left (norm_nonneg a))
    have h₁ : ∀ y ∈ closedBall (x+a) (stepSum L), DifferentiableAt ℝ f y := by
      intro y hy
      apply hf y
      have H := closedBall_shift_subset (x:=x) (y:=x+a) (s:=stepSum L) (t:=‖a‖) (by simp [dist_eq_norm]) hy
      simpa [stepSum] using H
    exact ((ih (x+a) h₁).comp x (differentiableAt_id.add_const a)).sub (ih x h₀)

lemma fderiv_fdList (L : List E) (f : E → F) (x : E)
    (hf : ∀ y ∈ closedBall x (stepSum L), DifferentiableAt ℝ f y) :
    fderiv ℝ (fdList L f) x = fdList L (fderiv ℝ f) x := by
  induction L generalizing x with
  | nil => rfl
  | cons a L ih =>
    have h₀ : ∀ y ∈ closedBall x (stepSum L), DifferentiableAt ℝ f y := by
      intro y hy
      apply hf y
      rw [mem_closedBall] at hy ⊢
      simpa only [stepSum,List.map_cons,List.sum_cons] using le_trans hy (le_add_of_nonneg_left (norm_nonneg a))
    have h₁ : ∀ y ∈ closedBall (x+a) (stepSum L), DifferentiableAt ℝ f y := by
      intro y hy
      apply hf y
      have H := closedBall_shift_subset (x:=x) (y:=x+a) (s:=stepSum L) (t:=‖a‖) (by simp [dist_eq_norm]) hy
      simpa [stepSum] using H
    change fderiv ℝ (fun y => fdList L f (y+a)-fdList L f y) x = _
    rw [fderiv_fun_sub ((differentiableAt_comp_add_right a).mpr (fdList_differentiable L f (x+a) h₁))
      (fdList_differentiable L f x h₀), fderiv_comp_add_right, ih _ h₁, ih _ h₀]
    rfl

/-- Product bound for finite differences, by iterated mean-value inequalities. -/
theorem fdList_bound (L : List E) (f : E → F) (x : E) {B : ℝ}
    (hf : ∀ y ∈ closedBall x (stepSum L), ContDiffAt ℝ (L.length:ℕ∞ω) f y)
    (hder : ∀ y ∈ closedBall x (stepSum L), ‖iteratedFDeriv ℝ L.length f y‖ ≤ B) :
    ‖fdList L f x‖ ≤ B * stepProd L := by
  induction L generalizing F x with
  | nil =>
    simpa [fdList,stepProd,norm_iteratedFDeriv_zero] using hder x (by simp [stepSum])
  | cons a L ih =>
    let g : E→F := fdList L f
    have hb (z:E) (hz : z∈closedBall x ‖a‖) :
        closedBall z (stepSum L) ⊆ closedBall x (stepSum (a::L)) := by
      intro y hy
      have H := closedBall_shift_subset (mem_closedBall.mp hz) hy
      simpa [stepSum] using H
    have hd (z:E) (hz:z∈closedBall x ‖a‖) :
        ∀ y ∈ closedBall z (stepSum L), DifferentiableAt ℝ f y := by
      intro y hy
      exact (hf y (hb z hz hy)).differentiableAt (by simp)
    have hg (z:E) (hz:z∈closedBall x ‖a‖) : DifferentiableAt ℝ g z :=
      fdList_differentiable L f z (hd z hz)
    have hgd (z:E) (hz:z∈closedBall x ‖a‖) : ‖fderiv ℝ g z‖≤B*stepProd L := by
      rw [show g=fdList L f from rfl, fderiv_fdList L f z (hd z hz)]
      refine ih (fderiv ℝ f) z ?_ ?_
      · intro y hy
        exact (hf y (hb z hz hy)).fderiv_right_succ
      · intro y hy
        rw [norm_iteratedFDeriv_fderiv]
        exact hder y (hb z hz hy)
    have H := (convex_closedBall x ‖a‖).norm_image_sub_le_of_norm_fderiv_le hg hgd
      (by simp : x∈closedBall x ‖a‖) (by simp [dist_eq_norm] : x+a∈closedBall x ‖a‖)
    simpa [g,fdList,fd,stepProd,mul_assoc,mul_comm,mul_left_comm] using H

end SphereSequence
#print axioms SphereSequence.fdList_bound
