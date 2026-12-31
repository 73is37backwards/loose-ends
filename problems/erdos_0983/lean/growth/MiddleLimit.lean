module
public import problems.erdos_0983.lean.growth.StretchFourLimit
public import problems.erdos_0983.lean.growth.StretchUpper
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

/-- The lower-excess exponent, written without case splits. -/
noncomputable def middleExponent (a : ℝ) : ℝ :=
  max (2/3-max a (1/3)) ((5-9*max a (1/3))/4)

theorem middleExponent_plateau {a : ℝ} (ha : a≤1/3) : middleExponent a=1/2 := by
  unfold middleExponent
  rw [max_eq_right ha]
  norm_num

theorem middleExponent_stretch {a : ℝ} (ha : a≤7/15) :
    middleExponent a=(5-9*max a (1/3))/4 := by
  have H : max a (1/3)≤7/15 := max_le ha (by norm_num)
  unfold middleExponent
  rw [max_eq_right (by linarith)]

theorem middleExponent_tail {a : ℝ} (ha : 7/15≤a) : middleExponent a=2/3-a := by
  have H : (1/3:ℝ)≤a := by linarith
  unfold middleExponent
  rw [max_eq_left H,max_eq_left (by linarith)]

theorem middleExponent_open {a : ℝ} (ha : 1/3<a) :
    middleExponent a=max (2/3-a) (5/4-9*a/4) := by
  unfold middleExponent
  rw [max_eq_left ha.le]
  ring_nf

theorem middle_lower_eventual {t:ℕ→ℕ} {a b:ℝ} (ha:a≤1/2)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a))
    (hb:b<middleExponent a) :
    ∀ᶠ n in atTop,b<log (f (n.primeCounting+t n) n:ℝ)/X n := by
  by_cases h : a≤7/15
  · exact stretch_four_lower h (by rwa [←middleExponent_stretch h]) ht0 ht
  · have ha' : 7/15<a := lt_of_not_ge h
    rw [middleExponent_tail ha'.le] at hb
    have hpos : 0<2/3-a := by linarith
    let c := (max b 0+(2/3-a))/2
    have hc : 0<c := by dsimp [c]; linarith [le_max_right b 0]
    have hbc : b<c := by dsimp [c]; linarith [le_max_left b 0,max_lt hb hpos]
    have hc' : c<2/3-a := by dsimp [c]; linarith [max_lt hb hpos]
    have H := polynomial_degree_lower (d:=3) (by omega) (by norm_num; linarith)
      (by linarith : a<1) ht0 ht hc (by norm_num; linarith)
    exact H.mono (fun n hn=>hbc.trans hn)

/-- Combine the complete lower bound and plateau upper bound with an upper
estimate for the middle/tail range. The endpoint can be supplied separately
by monotonicity in the number of input integers, never in the witness radius. -/
theorem middle_limit_of_upper {t:ℕ→ℕ} {a:ℝ} (ha:a≤1/2)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a))
    (hupper:1/3<a→∀ b:ℝ,middleExponent a<b→
      ∀ᶠ n in atTop,log (f (n.primeCounting+t n) n:ℝ)/X n<b) :
    Tendsto (fun n=>log (f (n.primeCounting+t n) n:ℝ)/X n) atTop (𝓝 (middleExponent a)) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb=>middle_lower_eventual ha ht0 ht hb,?_⟩
  intro b hb
  by_cases h : 1/3<a
  · exact hupper h b hb
  · rw [middleExponent_plateau (le_of_not_gt h)] at hb
    exact sqrt_upper_eventual (ht0.mono (fun n hn=>by omega)) hb

#print axioms middle_lower_eventual
#print axioms middle_limit_of_upper
end Erdos983Intermediate.Growth
