module
public import problems.erdos_0983.lean.growth.MiddleLimit
public import problems.erdos_0983.lean.growth.Endpoint
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology

/-- Source-shaped fixed-profile statement below and including the half-power
endpoint. Only the strict open-interval upper estimate remains an input. -/
theorem middle_exact_of_open_upper {k:ℕ→ℕ} {a:ℝ} (ha:a≤1/2)
    (hk:∀ᶠ n in atTop,n.primeCounting<k n ∧ k n≤n)
    (hta:Tendsto (fun n=>log ((k n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 a))
    (hupper:∀ {c:ℝ},1/3<c→c<1/2→∀ (j:ℕ→ℕ),
      (∀ᶠ n in atTop,n.primeCounting<j n ∧ j n≤n)→
      Tendsto (fun n=>log ((j n-n.primeCounting:ℕ):ℝ)/X n) atTop (𝓝 c)→
      ∀ {b:ℝ},middleExponent c<b→∀ᶠ n in atTop,log (f (j n) n:ℝ)/X n<b) :
    Tendsto (fun n=>log (f (k n) n:ℝ)/X n) atTop (𝓝 (middleExponent a)) := by
  let t:=fun n=>k n-n.primeCounting
  have ht0 : ∀ᶠ n in atTop,0<t n := hk.mono (fun n hn=>Nat.sub_pos_of_lt hn.1)
  have heq : ∀ᶠ n in atTop,n.primeCounting+t n=k n := hk.mono (fun n hn=>by dsimp [t]; omega)
  apply tendsto_order.mpr
  refine ⟨?_,?_⟩
  · intro b hb
    filter_upwards [middle_lower_eventual ha ht0 hta hb,heq] with n H J
    rw [J] at H
    exact H
  · intro b hb
    by_cases h : a≤1/3
    · rw [middleExponent_plateau h] at hb
      exact sqrt_upper_eventual (hk.mono (fun _ H=>H.1)) hb
    · by_cases he : a=1/2
      · subst a
        rw [middleExponent_tail (by norm_num : (7:ℝ)/15≤1/2)] at hb
        apply half_upper_from_below hk hta ?_ (by linarith)
        intro c hc hc' j hj htj b' hb'
        apply hupper (by linarith) hc' j hj htj
        rwa [middleExponent_tail hc.le]
      · exact hupper (lt_of_not_ge h) (lt_of_le_of_ne ha he) k hk hta hb

#print axioms middle_exact_of_open_upper
end Erdos983Intermediate.Growth
