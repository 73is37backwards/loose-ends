module

public import problems.dfpp_circular_reconfiguration.lean.criterion

/-! Real-lift semicircle-gap quadrilaterals, the doubling projection, and a general frozen-core transfer. An antipodal colouring avoids every exact semicircle-gap quadrilateral. -/

@[expose] public section


namespace PiecewiseRamsey

def Gaps3 (a b c u v w : ℝ) : Prop :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
  (u=b ∧ v=a ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨
  (u=c ∧ v=a ∧ w=b) ∨ (u=c ∧ v=b ∧ w=a)

/-- A quadrilateral whose fourth arc is a half-circle. The exact copy
is indexed starting immediately after that arc, so its antipodes are the first
and last points. The other three arc lengths may occur in all six orders.
For actual circle gaps one imposes positivity and `a+b+c=1/2`. -/
def HalfNear (a b c : ℝ) : Prop :=
  ∀ C : ℝ → Bool, PeriodOne C → ∀ ε > 0,
    ∃ (x u v w p q r s : ℝ), Gaps3 a b c u v w ∧
      |p-x| < ε ∧ |q-(x+u)| < ε ∧ |r-(x+u+v)| < ε ∧ |s-(x+1/2)| < ε ∧
      C p=C q ∧ C q=C r ∧ C r=C s

def TriNear (a b c : ℝ) : Prop :=
  ∀ C : ℝ → Bool, PeriodOne C → ∀ ε > 0,
    ∃ (x u v w p q r : ℝ), Gaps3 a b c u v w ∧
      |p-x| < ε ∧ |q-(x+u)| < ε ∧ |r-(x+u+v)| < ε ∧ C p=C q ∧ C q=C r

def Face {α : Type*} [DecidableEq α] (pos : α → ℝ) (a b c : ℝ) (E : Finset α) : Prop :=
  ∃ (i j k l : α) (u v w : ℝ) (J K L : ℤ),
    E = {i,j,k,l} ∧ Gaps3 a b c u v w ∧
    pos j+J=pos i+u ∧ pos k+K=pos i+u+v ∧ pos l+L=pos i+1/2

theorem half_near_from_frozen {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} (Hn : H.Nonempty)
    {pos : α → ℝ} {a b c : ℝ} (faces : ∀ E ∈ H, Face pos a b c E)
    (cert : ∀ w : α → Bool, Proper H w → ∃ core, FrozenCore H w core) :
    HalfNear a b c := by
  intro C P ε pe
  classical
  by_contra no
  apply not_robust_of_frozen Hn cert (pos:=pos) (C:=C) pe
  intro t errors good
  by_contra h
  have E' : ∃ E ∈ H, ∃ b : Bool, ∀ i ∈ E, C (t+pos i+errors i)=b := by
    by_contra! fail
    apply h
    intro E Ee b
    exact fail E Ee b
  obtain ⟨E,Ee,B,mono⟩ := E'
  obtain ⟨i,j,k,l,u,v,w,J,K,L,rfl,G,eJ,eK,eL⟩ := faces E Ee
  let x := t+pos i
  let p := t+pos i+errors i
  let q := t+pos j+errors j+(J:ℝ)
  let r := t+pos k+errors k+(K:ℝ)
  let s := t+pos l+errors l+(L:ℝ)
  have eqp : p-x=errors i := by unfold p x; ring
  have eqq : q-(x+u)=errors j := by unfold q x; linarith only [eJ]
  have eqr : r-(x+u+v)=errors k := by unfold r x; linarith only [eK]
  have eqs : s-(x+1/2)=errors l := by unfold s x; linarith only [eL]
  have cp : C p=B := mono i (by simp)
  have cq : C q=B := (P _ J).trans (mono j (by simp))
  have cr : C r=B := (P _ K).trans (mono k (by simp))
  have cs : C s=B := (P _ L).trans (mono l (by simp))
  exact no ⟨x,u,v,w,p,q,r,s,G,by simpa only [eqp] using good i,by simpa only [eqq] using good j,
    by simpa only [eqr] using good k,by simpa only [eqs] using good l,
    cp.trans cq.symm,cq.trans cr.symm,cr.trans cs.symm⟩

private theorem scale_gaps {a b c u v w : ℝ} (H : Gaps3 a b c u v w) :
    Gaps3 (2*a) (2*b) (2*c) (2*u) (2*v) (2*w) := by
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold Gaps3 <;> tauto

theorem doubling_projection {a b c : ℝ} (H : HalfNear a b c) : TriNear (2*a) (2*b) (2*c) := by
  intro C P ε pe
  let D (x : ℝ) := C (2*x)
  have per : PeriodOne D := by
    intro x k
    unfold D
    rw [show 2*(x+(k:ℝ))=2*x+(((2:ℤ)*k:ℤ):ℝ) by push_cast; ring,P]
  obtain ⟨x,u,v,w,p,q,r,s,G,hp,hq,hr,_,P1,P2,_⟩ := H D per (ε/2)
    (div_pos pe (by norm_num))
  have scale {x y : ℝ} (h : |x-y| < ε/2) : |2*x-2*y| < ε := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith only [h]
  refine ⟨2*x,2*u,2*v,2*w,2*p,2*q,2*r,scale_gaps G,scale hp,?_,?_,P1,P2⟩
  · rw [←mul_add]
    exact scale hq
  · rw [←mul_add,←mul_add]
    exact scale hr

end PiecewiseRamsey


namespace PiecewiseRamsey

noncomputable def antipodalColour (x : ℝ) : Bool := decide (⌊2*x⌋ % 2 = 0)

theorem antipodal_period : PeriodOne antipodalColour := by
  intro x k
  unfold antipodalColour
  have E : ⌊2*(x+(k:ℝ))⌋=⌊2*x⌋+(2:ℤ)*k := by
    rw [show 2*(x+(k:ℝ))=2*x+(((2:ℤ)*k:ℤ):ℝ) by push_cast; ring,Int.floor_add_intCast]
  rw [E,Int.add_mul_emod_self_left]

theorem antipodal_opposite (x : ℝ) : antipodalColour (x+1/2) ≠ antipodalColour x := by
  unfold antipodalColour
  rw [show 2*(x+1/2)=2*x+1 by ring,Int.floor_add_one]
  by_cases H : ⌊2*x⌋%2=0
  · have H' : (⌊2*x⌋+1)%2 ≠ 0 := by omega
    rw [decide_eq_true H,decide_eq_false H']
    decide
  · have H' : (⌊2*x⌋+1)%2 = 0 := by omega
    rw [decide_eq_false H,decide_eq_true H']
    decide

theorem no_exact_half_monochrom (x u v : ℝ) :
    ¬ (antipodalColour x=antipodalColour (x+u) ∧
       antipodalColour (x+u)=antipodalColour (x+u+v) ∧
       antipodalColour (x+u+v)=antipodalColour (x+1/2)) := by
  rintro ⟨A,B,C⟩
  exact antipodal_opposite x (A.trans (B.trans C)).symm

end PiecewiseRamsey
