module
public import problems.hollom_portier_souza_near_critical.lean.Projective
@[expose] public section
namespace RLONearCritical
noncomputable section

def angleLo {m:ℕ}(β:ℕ→ℝ)(j:Fin m):ℝ := β (2*j.val+1)
def angleHi {m:ℕ}(β:ℕ→ℝ)(j:Fin m):ℝ := β (2*j.val+2)

theorem pairAngle_eq_unwrapped {m:ℕ}(β:ℕ→ℝ)(hz:β 0=0)(i:Option (Fin m×Bool)):
    pairAngle (@angleLo m β) (@angleHi m β) i=β (pairIndex i).val := by
  cases i with
  | none => simpa [pairIndex,pairAngle] using hz.symm
  | some i =>
    obtain ⟨j,b⟩:=i
    cases b <;> rfl

/-- Only the minimum-arc angle construction and its geometric estimates
enter this interface. The full Cartesian bridge below is exact. -/
def LiAnglePremise:Prop := ∀ (m:ℕ)(θ:Fin (2*m+1)→ℝ),
    (∀ i,0≤θ i ∧ θ i<Real.pi) →
    ∃ (β:ℕ→ℝ)(e:Equiv.Perm (Fin (2*m+1)))(g:Fin (2*m+1)→Bool),
      β 0=0 ∧
      (∀ i:Fin (2*m+1), β i.val=θ (e i)-θ (e 0)+(if g i then Real.pi else 0)) ∧
      (∀ j:Fin m,0≤angleLo β j ∧ angleLo β j≤angleHi β j ∧
        angleHi β j≤Real.pi ∧ angleHi β j≤2*angleLo β j ∧
        Real.pi-angleLo β j≤2*(Real.pi-angleHi β j)) ∧
      LiConditions (chordA (@angleLo m β) (@angleHi m β)) (chordB (@angleLo m β) (@angleHi m β))


theorem liPairing_of_angle_premise (hAngle:LiAnglePremise):LiPairingPremise := by
  intro m x y hUnit
  obtain ⟨θ,f,hθ,hcos,hsin⟩:=projective_family x y hUnit
  obtain ⟨β,e,g,hz,hβ,hend,hLi⟩:=hAngle m θ hθ
  let E:Option (Fin m×Bool)≃Fin (2*m+1):=(pairIndexEquiv m).trans e
  let F:Option (Fin m×Bool)→Bool:=fun i=>projectiveFlip (g (pairIndex i)) (f (E i))
  refine ⟨angleLo β,angleHi β,E,F,Real.cos (θ (e 0)),Real.sin (θ (e 0)),?_,hend,hLi,?_,?_⟩
  · linarith [Real.sin_sq_add_cos_sq (θ (e 0))]
  · intro i
    have hX:Real.cos (θ (E i))=(if f (E i) then -x (E i) else x (E i)) := congrFun hcos (E i)
    have hY:Real.sin (θ (E i))=(if f (E i) then -y (E i) else y (E i)) := congrFun hsin (E i)
    have H:=projective_rotate_flag (α:=θ (e 0)) (g:=g (pairIndex i)) hX hY
    have hE:E i=e (pairIndex i) := rfl
    unfold pairX
    rw [pairAngle_eq_unwrapped β hz i,hβ (pairIndex i)]
    rw [←hE]
    exact H.1
  · intro i
    have hX:Real.cos (θ (E i))=(if f (E i) then -x (E i) else x (E i)) := congrFun hcos (E i)
    have hY:Real.sin (θ (E i))=(if f (E i) then -y (E i) else y (E i)) := congrFun hsin (E i)
    have H:=projective_rotate_flag (α:=θ (e 0)) (g:=g (pairIndex i)) hX hY
    have hE:E i=e (pairIndex i) := rfl
    unfold pairY
    rw [pairAngle_eq_unwrapped β hz i,hβ (pairIndex i)]
    rw [←hE]
    exact H.2

#print axioms pairAngle_eq_unwrapped
#print axioms liPairing_of_angle_premise
end
end RLONearCritical
