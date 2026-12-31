module
public import problems.erdos_0983.lean.growth.WideScalar
public import problems.erdos_0983.lean.growth.PolyLimit
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology
theorem wideExponent_attained {a:ℝ} (ha:1/2≤a) (ha1:a<1) :
    ∃ d:ℕ, 3≤d ∧ polyRate a d=polyExponent a := by
  classical
  have hpos := wideExponent_pos ha ha1
  obtain ⟨d0,hd0,hRate⟩ := wideRate_exists_gt ha (show polyExponent a/2<polyExponent a by linarith)
  have hR : 0<polyRate a d0 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max (d0:ℝ) (2+1/polyRate a d0))
  have hd0N : d0≤N := by
    have H := (le_max_left (d0:ℝ) (2+1/polyRate a d0)).trans_lt hN
    exact_mod_cast H.le
  let I := Finset.Icc 3 N
  have hd0I : d0∈I := Finset.mem_Icc.mpr ⟨hd0,hd0N⟩
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image I (polyRate a) ⟨d0,hd0I⟩
  have hd3 := (Finset.mem_Icc.mp hd).1
  have hmax0 := hmax d0 hd0I
  refine ⟨d,hd3,le_antisymm (wideRate_le_exponent ha hd3) ?_⟩
  apply csSup_le (polyRates_nonempty a)
  intro x hx
  change ∃ j:ℕ,3≤j ∧ x=polyRate a j at hx
  obtain ⟨j,hj,rfl⟩ := hx
  by_cases hjN : j≤N
  · exact hmax j (Finset.mem_Icc.mpr ⟨hj,hjN⟩)
  · have H0 : 2+1/polyRate a d0 < (j:ℝ) := by
      exact (le_max_right _ _).trans_lt (hN.trans (by exact_mod_cast (show N<j by omega)))
    have Hjpos : 0<(j:ℝ)-2 := by
      have H : (3:ℝ)≤j := by exact_mod_cast hj
      linarith
    have H1 : 1/polyRate a d0 < (j:ℝ)-2 := by linarith
    have H2 := (div_lt_iff₀ hR).mp H1
    have H3 : 1/((j:ℝ)-2)<polyRate a d0 := (div_lt_iff₀ Hjpos).mpr (by linarith [H2])
    exact (polyRate_tail_bound (show 0≤a by linarith) hj).trans (H3.le.trans hmax0)

theorem wide_limit_of_upper {t:ℕ→ℕ} {a:ℝ} (ha:1/2<a) (ha1:a<1)
    (ht:∀ᶠ n in atTop,0<t n)
    (hta:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a))
    (hupper:∀ b:ℝ,polyExponent a<b→
      ∀ᶠ n in atTop,log (f (n.primeCounting+t n) n:ℝ)/X n<b) :
    Tendsto (fun n=>log (f (n.primeCounting+t n) n:ℝ)/X n) atTop (𝓝 (polyExponent a)) := by
  have hpos:=wideExponent_pos ha.le ha1
  apply tendsto_order.mpr
  refine ⟨?_,hupper⟩
  intro b hb
  let c := (max b 0+polyExponent a)/2
  have hc0 : 0<c := by dsimp [c]; linarith [le_max_right b 0]
  have hc : c<polyExponent a := by dsimp [c]; linarith [max_lt hb hpos]
  have hbc : b<c := by dsimp [c]; linarith [le_max_left b 0,max_lt hb hpos]
  obtain ⟨d,hd,hcd⟩ := wideRate_exists_gt ha.le hc
  have hdR : (3:ℝ)≤d := by exact_mod_cast hd
  have haD : 1/(d:ℝ)<a := by
    have H : 1/(d:ℝ)≤1/3 := by gcongr
    linarith
  exact (polynomial_degree_lower hd haD ha1 ht hta hc0 hcd).mono (fun n hn=>hbc.trans hn)


#print axioms wideExponent_attained
#print axioms wide_limit_of_upper
end Erdos983Intermediate.Growth
