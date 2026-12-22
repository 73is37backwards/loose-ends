module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.UyarBridge
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

def exponentAt (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (p:ℕ) : ℕ :=
  if h:p.Prime then v (e.symm ⟨p,h⟩) else 0

def cutoffModel (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) : ℕ :=
  ∏ p∈y.primesLE,p^exponentAt e v p

def cutoffOccupancy (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) : ℝ :=
  occupancy (cutoffModel e y v)

def limitOccupancy (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : ℝ :=
  ⨅ y:ℕ,cutoffOccupancy e y v

theorem occupancy_nonneg (n:ℕ) : 0≤occupancy n := by
  unfold occupancy length
  exact div_nonneg measureReal_nonneg (by positivity)

theorem occupancy_le_one (n:ℕ) : occupancy n≤1 := by
  by_cases hn : n=0
  · simp [hn,occupancy]
  · have hc : 0<n.divisors.card :=
      Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩⟩
    unfold occupancy length cover
    apply (div_le_one (by exact_mod_cast hc)).mpr
    have H := measureReal_biUnion_finset_le (μ:=volume) (divisorCenters n) (fun a=>Set.Ico a (a+1))
    have he : ∀ a:ℝ, volume.real (Set.Ico a (a+1))=1 := by
      intro a
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    simp_rw [he] at H
    exact H.trans (by simp; exact_mod_cast (Finset.card_image_le : (divisorCenters n).card≤n.divisors.card))

theorem cutoffModel_pos (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) : 0<cutoffModel e y v := by
  unfold cutoffModel
  exact Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primesLE hp).pos _)

theorem cutoffOccupancy_anti (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Antitone (fun y=>cutoffOccupancy e y v) := by
  intro a b hab
  have hs : a.primesLE⊆b.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hab,Nat.prime_of_mem_primesLE hp⟩
  let r := ∏ p∈b.primesLE\a.primesLE,p^exponentAt e v p
  have he : cutoffModel e b v=cutoffModel e a v*r := by
    unfold cutoffModel
    dsimp [r]
    rw [mul_comm,Finset.prod_sdiff hs]
  have hr : 0<r := Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).pos _)
  have hc : (cutoffModel e a v).Coprime r := by
    unfold cutoffModel r
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1) (fun h=>(Finset.mem_sdiff.mp hq).2 (h ▸ hp))
  unfold cutoffOccupancy
  dsimp only
  rw [he]
  exact occupancy_mul_le _ _ (cutoffModel_pos e a v) hr hc

theorem cutoffOccupancy_tendsto (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Tendsto (fun y=>cutoffOccupancy e y v) atTop (𝓝 (limitOccupancy e v)) :=
  tendsto_atTop_ciInf (cutoffOccupancy_anti e v) ⟨0,fun _ ⟨_,hy⟩=>hy ▸ occupancy_nonneg _⟩

theorem cutoffModel_measurable (e:ℕ≃Nat.Primes) (y:ℕ) :
    Measurable (cutoffModel e y) := by
  unfold cutoffModel
  apply Finset.measurable_prod
  intro p hp
  have H := Nat.prime_of_mem_primesLE hp
  simp only [exponentAt,dite_eq_left H]
  exact (measurable_of_countable (fun k:ℕ=>p^k)).comp (measurable_pi_apply _)

theorem cutoffOccupancy_measurable (e:ℕ≃Nat.Primes) (y:ℕ) :
    Measurable (cutoffOccupancy e y) :=
  (measurable_of_countable occupancy).comp (cutoffModel_measurable e y)

theorem limitOccupancy_measurable (e:ℕ≃Nat.Primes) :
    Measurable (limitOccupancy e) :=
  Measurable.iInf (cutoffOccupancy_measurable e)

theorem limitOccupancy_nonneg (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : 0≤limitOccupancy e v :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (cutoffOccupancy_tendsto e v) (Eventually.of_forall (fun _=>occupancy_nonneg _))

theorem limitOccupancy_le_one (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : limitOccupancy e v≤1 :=
  le_of_tendsto' (cutoffOccupancy_tendsto e v) (fun _=>occupancy_le_one _)

theorem model_means_converge (e:ℕ≃Nat.Primes) (f:ℝ→ℝ) (hf:Continuous f)
    (B:ℝ) (hB:∀ x,|f x|≤B) :
    Tendsto (fun j=>∫ v,f (cutoffOccupancy e (scaleStart j) v) ∂geometricPrimeModel
      (fun i=>(e i).val) (fun i=>(e i).property.two_le)) atTop
      (𝓝 (∫ v,f (limitOccupancy e v) ∂geometricPrimeModel (fun i=>(e i).val) (fun i=>(e i).property.two_le))) := by
  let μ:=geometricPrimeModel (fun i=>(e i).val) (fun i=>(e i).property.two_le)
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro j
    exact (hf.measurable.comp (cutoffOccupancy_measurable e _)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ (by simpa only [Real.norm_eq_abs] using fun v=>hB (cutoffOccupancy e (scaleStart j) v))
  · exact ae_of_all _ (fun v=>(hf.continuousAt.tendsto.comp ((cutoffOccupancy_tendsto e v).comp scaleStart_unbounded)))

#print axioms cutoffOccupancy_tendsto
#print axioms model_means_converge
end
end Occupancy
