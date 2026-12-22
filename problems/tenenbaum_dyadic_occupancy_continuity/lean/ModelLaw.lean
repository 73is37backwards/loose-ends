module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixModel
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.TailWitness
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section
set_option maxHeartbeats 600000

def fullModel (e:ℕ≃Nat.Primes) : Measure (ℕ→ℕ) :=
  geometricPrimeModel (fun i=>(e i).val) (fun i=>(e i).property.two_le)

instance fullModel_probability (e:ℕ≃Nat.Primes) : IsProbabilityMeasure (fullModel e) := by
  unfold fullModel
  infer_instance

theorem smoothAt_eq_smoothPart (y n:ℕ) :
    smoothAt y n=smoothPart (fun p:y.primesLE=>p.val) n := by
  unfold smoothAt smoothPart
  exact (Finset.prod_coe_sort y.primesLE (fun p=>p^n.factorization p)).symm

theorem cutoffModel_eq_smoothModel (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) :
    cutoffModel e y v = smoothModel (fun p:y.primesLE=>p.val)
      (primeRestrict e y.primesLE (fun _ hp=>Nat.prime_of_mem_primesLE hp) v) := by
  unfold cutoffModel smoothModel
  rw [←Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro p _
  simp [exponentAt,primeRestrict,Nat.prime_of_mem_primesLE p.property]

theorem finite_cutoff_law (e:ℕ≃Nat.Primes) (j:ℕ) (f:ℝ→ℝ) (B:ℝ)
    (hB:0<B) (hf:∀ x,|f x|≤B) :
    Tendsto (naturalAverage (f∘occupancyAt j)) atTop
      (𝓝 (∫ v,f (cutoffOccupancy e (scaleStart j) v) ∂fullModel e)) := by
  let y:=scaleStart j
  let P:=y.primesLE
  let p:P→ℕ:=Subtype.val
  have hp:∀ i:P,(p i).Prime := fun i=>Nat.prime_of_mem_primesLE i.property
  have H := finite_smooth_law p hp Subtype.val_injective (f∘occupancy) B hB (fun n=>hf _)
  have he : (∫ v,f (cutoffOccupancy e y v) ∂fullModel e) =
      ∫ k,f (occupancy (smoothModel p k)) ∂geometricPrimeModel p (fun i=>(hp i).two_le) := by
    let r:=primeRestrict e P (fun _ hp=>Nat.prime_of_mem_primesLE hp)
    let g : (P→ℕ)→ℝ:=fun k=>f (occupancy (smoothModel p k))
    have hg : Measurable g := measurable_of_countable _
    have hr : Measurable r := measurable_primeRestrict _ _ _
    have H := integral_map (μ:=fullModel e) hr.aemeasurable (f:=g) hg.aestronglyMeasurable
    rw [show (fullModel e).map r=geometricPrimeModel p (fun i=>(hp i).two_le) from geometric_restrict_law _ _ _] at H
    change (∫ v,f (cutoffOccupancy e y v) ∂fullModel e) = ∫ k,g k ∂geometricPrimeModel p (fun i=>(hp i).two_le)
    rw [H]
    apply integral_congr_ae
    exact ae_of_all _ (fun v=>by
      change f (occupancy (cutoffModel e y v))=f (occupancy (smoothModel p (r v)))
      rw [cutoffModel_eq_smoothModel])
  rw [he]
  change Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,f (occupancy (smoothAt y n)))/(N:ℝ)) atTop
    (𝓝 (∫ k,f (occupancy (smoothModel p k)) ∂geometricPrimeModel p (fun i=>(hp i).two_le)))
  simp_rw [smoothAt_eq_smoothPart]
  exact H

/-- Literal natural-number law for the original open-left, closed-right dyadic
bins, transported through the independent prime model. The only two external
phase approximation estimates are those of Uyar. -/
theorem lower_dyadic_model_law (e:ℕ≃Nat.Primes) (splitAverage:ℕ→ℕ→ℝ)
    (hC:UyarCollision splitAverage) (hM:UyarMixing splitAverage)
    (f:ℝ→ℝ) (L B:ℝ) (hL:0≤L) (hB:0≤B)
    (hLip:∀ x y,|f x-f y|≤L*|x-y|) (hbound:∀ x,|f x|≤B) :
    Tendsto (naturalAverage (f∘lowerDyadicRatio)) atTop
      (𝓝 (∫ v,f (limitOccupancy e v) ∂fullModel e)) := by
  apply lower_law_from_upper f L hL hLip
  have hLip' : LipschitzWith ⟨L,hL⟩ f :=
    lipschitzWith_iff_dist_le_mul.mpr (fun x y=>by
      rw [Real.dist_eq,Real.dist_eq]
      exact hLip x y)
  apply approximate_means_limit upperDyadicRatio occupancyAt f L B hL hB hLip hbound
    (fun j=>∫ v,f (cutoffOccupancy e (scaleStart j) v) ∂fullModel e)
  · exact uyar_approximation splitAverage hC hM
  · intro j
    exact finite_cutoff_law e j f (B+1) (by linarith) (fun x=>(hbound x).trans (by linarith))
  · exact model_means_converge e f hLip'.continuous B hbound

#print axioms lower_dyadic_model_law
end
end Occupancy
