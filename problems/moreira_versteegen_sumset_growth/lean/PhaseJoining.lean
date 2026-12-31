module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseGeneric
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section

namespace MoreiraVersteegenGrowth
set_option linter.unusedSectionVars false
open Finset Filter Topology MeasureTheory
open scoped BigOperators BoundedContinuousFunction

variable {X K : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [T2Space K]
  [MeasurableAdd₂ K] [MeasurableSub₂ K]

/-- The diagonal system on the original space and a compact rotation. -/
def phaseAction (T : ℤ → X → X) (α : ℤ → K) (t : ℤ) (p : X × K) :
    X × K := (T t p.1, p.2 + α t)

/-- The graph measure of a measurable rotation factor. -/
noncomputable def phaseGraph (μ : Measure X) (κ : X → K) : Measure (X × K) :=
  μ.map (fun x => (x, κ x))

/-- The offset of an ergodic joining over a measurable rotation factor is constant.
Thus the joining is exactly one translate of the graph measure. -/
theorem ergodic_lift_is_shifted_graph (T : ℤ → X → X) (α : ℤ → K)
    (κ : X → K) (hκ : Measurable κ) (μ : Measure X) (ρ : Measure (X × K))
    (hproj : ρ.map Prod.fst = μ)
    (hErg : Ergodic (phaseAction T α 1) ρ)
    (hfactor : ∀ᵐ x ∂μ, κ (T 1 x) = κ x + α 1) :
    ∃ c : K, ρ = phaseGraph μ (fun x => κ x + c) := by
  let D : X × K → K := fun p => p.2 - κ p.1
  have hmD : Measurable D := measurable_snd.sub (hκ.comp measurable_fst)
  have heq : ∀ᵐ p ∂ρ, κ (T 1 p.1) = κ p.1 + α 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hproj.symm ▸ hfactor)
  have hInv : D ∘ phaseAction T α 1 =ᵐ[ρ] D := by
    filter_upwards [heq] with p hp
    change p.2 + α 1 - κ (T 1 p.1) = p.2 - κ p.1
    rw [hp]
    abel
  obtain ⟨c,hc⟩ := hErg.ae_eq_const_of_ae_eq_comp₀ hmD.nullMeasurable hInv
  let g : X → X × K := fun x => (x, κ x + c)
  have hmg : Measurable g := measurable_id.prodMk (hκ.add_const c)
  have hgraph : g ∘ Prod.fst =ᵐ[ρ] id := by
    filter_upwards [hc] with p hp
    change p.2 - κ p.1 = c at hp
    change (p.1, κ p.1 + c) = p
    have hh : κ p.1 + c = p.2 := by rw [← hp]; abel
    exact Prod.ext rfl hh
  refine ⟨c,?_⟩
  change ρ = μ.map g
  calc
    ρ = ρ.map id := by rw [Measure.map_id]
    _ = ρ.map (g ∘ Prod.fst) := Measure.map_congr hgraph.symm
    _ = (ρ.map Prod.fst).map g := (Measure.map_map hmg measurable_fst).symm
    _ = μ.map g := by rw [hproj]

/-- Translation of the rotation coordinate does not translate any time index. -/
theorem generic_shifted_graph_rebase (T : ℤ → X → X) (α : ℤ → K)
    (κ : X → K) (hκ : Measurable κ) (μ : Measure X)
    (w : X) (c : K) (F : ℕ → Finset ℤ)
    (hgen : Generic (phaseAction T α) (w, 0) F
      (phaseGraph μ (fun x => κ x + c))) :
    Generic (phaseAction T α) (w, -c) F (phaseGraph μ κ) := by
  let p : X × K → X × K := fun z => (z.1, z.2 - c)
  have hp : Continuous p := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have heq : ∀ t x, p (phaseAction T α t x) = phaseAction T α t (p x) := by
    intro t x
    change (T t x.1, x.2 + α t - c) = (T t x.1, (x.2-c) + α t)
    congr 1
    abel
  have hg := generic_map hgen p hp heq
  have hw : p (w,0) = (w,-c) := by simp [p]
  have hmg : Measurable (fun x : X => (x, κ x + c)) := measurable_id.prodMk (hκ.add_const c)
  have hm : (phaseGraph μ (fun x => κ x + c)).map p = phaseGraph μ κ := by
    rw [phaseGraph, phaseGraph, Measure.map_map hp.measurable hmg]
    congr 1
    funext x
    simp [p]
  rw [hw, hm] at hg
  exact hg

/-- Two measurable factor coordinates over the same rotation differ by a constant phase
on an ergodic system. -/
theorem phase_difference_const (T : ℤ → X → X) (α : ℤ → K)
    (μ : Measure X) (hErg : Ergodic (T 1) μ) (k₀ k₁ : X → K)
    (hk₀ : Measurable k₀) (hk₁ : Measurable k₁)
    (h₀ : ∀ᵐ x ∂μ, k₀ (T 1 x) = k₀ x + α 1)
    (h₁ : ∀ᵐ x ∂μ, k₁ (T 1 x) = k₁ x + α 1) :
    ∃ c : K, ∀ᵐ x ∂μ, k₁ x = k₀ x + c := by
  let D : X → K := fun x => k₁ x - k₀ x
  have hm : Measurable D := hk₁.sub hk₀
  have he : D ∘ T 1 =ᵐ[μ] D := by
    filter_upwards [h₀,h₁] with x h₀x h₁x
    change k₁ (T 1 x) - k₀ (T 1 x) = k₁ x - k₀ x
    rw [h₀x,h₁x]
    abel
  obtain ⟨c,hc⟩ := hErg.ae_eq_const_of_ae_eq_comp₀ hm.nullMeasurable he
  refine ⟨c,?_⟩
  filter_upwards [hc] with x hx
  change k₁ x - k₀ x = c at hx
  rw [← hx]
  abel

end MoreiraVersteegenGrowth
