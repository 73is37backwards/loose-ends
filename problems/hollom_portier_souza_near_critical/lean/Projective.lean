module
public import problems.hollom_portier_souza_near_critical.lean.ChordGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
@[expose] public section
namespace RLONearCritical
noncomputable section

/-- Each unit Cartesian vector has an orientation with a projective angle
in the half-open interval [0,π). At the boundary, choose (1,0). -/
theorem projective_angle (x y:ℝ) (h:x^2+y^2=1) :
    ∃ (θ:ℝ)(f:Bool), 0≤θ ∧ θ<Real.pi ∧
      Real.cos θ=(if f then -x else x) ∧
      Real.sin θ=(if f then -y else y) := by
  let f : Bool := decide (y<0 ∨ (y=0 ∧ x<0))
  let a := if f then -x else x
  let b := if f then -y else y
  have hunit:a^2+b^2=1 := by
    cases hf:f <;> simp [a,b,hf,h]
  have hb:0≤b := by
    unfold b f
    split_ifs with hflip
    · simp only [decide_eq_true_eq] at hflip
      rcases hflip with H|⟨H,_⟩ <;> linarith
    · simp only [decide_eq_true_eq] at hflip
      by_contra! H
      exact hflip (Or.inl H)
  have ha0: b=0 → 0≤a := by
    intro hz
    unfold a b f at *
    split_ifs at hz ⊢ with hflip
    · simp only [decide_eq_true_eq] at hflip
      rcases hflip with H|⟨H,K⟩ <;> linarith
    · simp only [decide_eq_true_eq] at hflip
      by_contra! H
      exact hflip (Or.inr ⟨hz,H⟩)
  have hm: -1<a := by
    by_contra! H
    have H0:a^2≤1 := by nlinarith [sq_nonneg b]
    have H1:a= -1 := by nlinarith [sq_nonneg (a+1)]
    have H2:b=0 := by rw [H1] at hunit; nlinarith
    linarith [ha0 H2]
  have hM:a≤1 := by nlinarith [sq_nonneg b]
  refine ⟨Real.arccos a,f,Real.arccos_nonneg a,Real.arccos_lt_pi.mpr hm,Real.cos_arccos (le_of_lt hm) hM,?_⟩
  rw [Real.sin_arccos]
  change √(1-a^2)=b
  have H:1-a^2=b^2 := by linarith
  rw [H,Real.sqrt_sq hb]

theorem projective_family {ι:Type*} (x y:ι→ℝ) (h:∀i,x i^2+y i^2=1):
    ∃ (θ:ι→ℝ)(f:ι→Bool),
      (∀i,0≤θ i ∧ θ i<Real.pi) ∧
      Real.cos ∘ θ = oriented f x ∧ Real.sin ∘ θ = oriented f y := by
  choose θ f hs using fun i => projective_angle (x i) (y i) (h i)
  refine ⟨θ,f,fun i=>⟨(hs i).1,(hs i).2.1⟩,?_,?_⟩
  · funext i
    exact (hs i).2.2.1
  · funext i
    exact (hs i).2.2.2

/-- The extra half-turn in the chosen projective unwrap is absorbed by
flipping the original orientation flag, including coincident endpoints. -/
def projectiveFlip (g f:Bool):Bool := if g then !f else f

theorem projective_rotate_flag {α θ x y:ℝ} {f g:Bool}
    (hx:Real.cos θ=(if f then -x else x)) (hy:Real.sin θ=(if f then -y else y)):
    Real.cos (θ-α+(if g then Real.pi else 0))=
      Real.cos α*(if projectiveFlip g f then -x else x)+
      Real.sin α*(if projectiveFlip g f then -y else y) ∧
    Real.sin (θ-α+(if g then Real.pi else 0))=
      -Real.sin α*(if projectiveFlip g f then -x else x)+
      Real.cos α*(if projectiveFlip g f then -y else y) := by
  cases g <;> cases f <;>
    simp [projectiveFlip,Real.cos_add_pi,Real.sin_add_pi,Real.cos_sub,Real.sin_sub,hx,hy] <;> constructor <;> ring

/-- The anchor is at index zero; the consecutive remaining points are
paired exactly as (1,2), (3,4), ... in the unwrapped order. -/
def pairIndex {m:ℕ} : Option (Fin m×Bool)→Fin (2*m+1)
  | none => ⟨0,by omega⟩
  | some (j,b) => ⟨2*j.val + (if b then 2 else 1),by
      cases b
      · simp
      · simp; omega⟩

theorem pairIndex_injective (m:ℕ):Function.Injective (@pairIndex m) := by
  intro i j h
  have H := congrArg Fin.val h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      rcases j with ⟨j,b⟩
      cases b <;> simp [pairIndex] at H
  | some i =>
    cases j with
    | none =>
      rcases i with ⟨i,b⟩
      cases b <;> simp [pairIndex] at H
    | some j =>
      rcases i with ⟨i,b⟩
      rcases j with ⟨j,c⟩
      cases b <;> cases c <;> simp [pairIndex] at H ⊢
      all_goals first | exact Fin.ext (by omega) | omega

def pairIndexEquiv (m:ℕ):Option (Fin m×Bool)≃Fin (2*m+1) :=
  Equiv.ofBijective pairIndex ((Fintype.bijective_iff_injective_and_card pairIndex).mpr
    ⟨pairIndex_injective m,by simp; omega⟩)

#print axioms projective_angle
#print axioms projective_family
#print axioms projective_rotate_flag
#print axioms pairIndex_injective
#print axioms pairIndexEquiv
end
end RLONearCritical
