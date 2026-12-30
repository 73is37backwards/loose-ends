module
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedMass
@[expose] public section

namespace ErdosSarkozySharp
open Finset Real Filter
open scoped BigOperators Topology

noncomputable def selectedSum {α:Type*} (c:α→ℝ) (U:Finset α) : ℝ := ∑ p∈U,c p
noncomputable def meanSum {α:Type*} (P:Finset α) (w c:α→ℝ) : ℝ := ∑ p∈P,c p*w p

/-- Four simultaneous finite Bernoulli controls: two concentration events,
a Markov size event, and at least one selected point from the tail. -/
theorem four_good_events {α:Type*} [DecidableEq α]
    (P:Finset α) (w c₁ c₂ c₃ c₄:α→ℝ) {b₁ b₂ b₃:ℝ}
    (hw:∀ p∈P,0≤w p ∧ w p≤1)
    (hb₁:0<b₁) (hb₂:0<b₂) (hb₃:0<b₃)
    (hc₃:∀ p∈P,0≤c₃ p)
    (h₁:(∑ p∈P,(c₁ p)^2*w p)/b₁^2≤1/8)
    (h₂:(∑ p∈P,(c₂ p)^2*w p)/b₂^2≤1/8)
    (h₃:meanSum P w c₃/b₃≤1/8)
    (h₄pos:0<meanSum P w c₄)
    (h₄:(∑ p∈P,(c₄ p)^2*w p)/(meanSum P w c₄)^2≤1/8) :
    (1/2:ℝ)≤eventMass P w (fun U=>
      |selectedSum c₁ U-meanSum P w c₁|<b₁ ∧ |selectedSum c₂ U-meanSum P w c₂|<b₂ ∧
      selectedSum c₃ U<b₃ ∧ 0<selectedSum c₄ U) := by
  classical
  let B₁ := fun U=>b₁≤|selectedSum c₁ U-meanSum P w c₁|
  let B₂ := fun U=>b₂≤|selectedSum c₂ U-meanSum P w c₂|
  let B₃ := fun U=>b₃≤selectedSum c₃ U
  let B₄ := fun U=>selectedSum c₄ U≤0
  have H₁ : eventMass P w B₁≤1/8 := (eventMass_chebyshev P w c₁ hw hb₁).trans h₁
  have H₂ : eventMass P w B₂≤1/8 := (eventMass_chebyshev P w c₂ hw hb₂).trans h₂
  have H₃ : eventMass P w B₃≤1/8 := by
    have H:=eventMass_markov P w (selectedSum c₃) hw
      (fun U hU=>sum_nonneg (fun p hp=>hc₃ p (hU hp))) hb₃
    rw [show expectation P w (selectedSum c₃)=meanSum P w c₃ from expectation_selected_sum P w c₃] at H
    exact H.trans h₃
  have H₄ : eventMass P w B₄≤1/8 := by
    have H:=eventMass_mono P w (G:=B₄)
      (H:=fun U=>meanSum P w c₄≤|selectedSum c₄ U-meanSum P w c₄|) hw (by
        intro U hU h
        change selectedSum c₄ U≤0 at h
        rw [abs_of_nonpos (by linarith)]
        linarith)
    exact H.trans ((eventMass_chebyshev P w c₄ hw h₄pos).trans h₄)
  let G := fun U=> |selectedSum c₁ U-meanSum P w c₁|<b₁ ∧ |selectedSum c₂ U-meanSum P w c₂|<b₂ ∧
      selectedSum c₃ U<b₃ ∧ 0<selectedSum c₄ U
  have Hbad : eventMass P w (fun U=>¬G U)≤
      eventMass P w (fun U=>B₁ U∨B₂ U∨B₃ U∨B₄ U) := by
    apply eventMass_mono P w hw
    intro U hU h
    by_contra! hn
    exact h ⟨lt_of_not_ge hn.1,lt_of_not_ge hn.2.1,lt_of_not_ge hn.2.2.1,lt_of_not_ge hn.2.2.2⟩
  have Hbad' := eventMass_union_le P w B₁ (fun U=>B₂ U∨B₃ U∨B₄ U) hw
  have Hbad'' := eventMass_union_le P w B₂ (fun U=>B₃ U∨B₄ U) hw
  have Hbad''' := eventMass_union_le P w B₃ B₄ hw
  have Q := eventMass_compl P w G
  change (1/2:ℝ)≤eventMass P w G
  linarith

#print axioms four_good_events
end ErdosSarkozySharp
