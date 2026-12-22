module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshStep
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensCore
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeTransfer
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def maskShift {P:Finset ℕ} (A:Finset P) (s:P→Fin 3) : ℝ :=
  ∑ i:P, if i∈A then triSign (s i)*Real.log i.val else 0

def maskCenters {P:Finset ℕ} (A:Finset P) : Finset ℝ :=
  Finset.univ.image (maskShift A)

theorem maskCenters_eq {P:Finset ℕ} (ω:PrimeBits P) :
    maskCenters (selectedIndices ω)=ratioCenters P ω := by
  unfold maskCenters ratioCenters
  congr 1
  funext s
  apply Finset.sum_congr rfl
  intro i _
  simp [selectedIndices]

def noMaskWitness {P:Finset ℕ} (c η:ℝ) : Set (Finset P) :=
    {A|¬∃ a∈maskCenters A,|a-c|≤η}

theorem finite_geometric_no_witness (P:Finset ℕ) (hp:∀ i:P, 2 ≤ i.val) (c η:ℝ) :
    (geometricPrimeModel (fun i:P=>i.val) hp).real {v|selectedExp v∈noMaskWitness c η} =
      eventProb (noShiftedWitness P c η) := by
  rw [finite_mask_event]
  congr 1
  ext ω
  simp [noMaskWitness,noShiftedWitness,maskCenters_eq]

def primeSubIndex (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime) :
    P ≃ {i:ℕ // (e i).val∈P} where
  toFun p:=⟨e.symm (⟨p.val,hp p.val p.property⟩:Nat.Primes),by
    exact (congrArg (fun q:Nat.Primes=>q.val∈P) (e.apply_symm_apply (⟨p.val,hp p.val p.property⟩:Nat.Primes))).mpr p.property⟩
  invFun i:=⟨(e i.val).val,i.property⟩
  left_inv p:=by
    apply Subtype.ext
    change (e (e.symm (⟨p.val,hp p.val p.property⟩:Nat.Primes))).val=p.val
    exact congrArg (fun q:Nat.Primes=>q.val) (e.apply_symm_apply (⟨p.val,hp p.val p.property⟩:Nat.Primes))
  right_inv i:=by
    apply Subtype.ext
    change e.symm (e i.val)=i.val
    exact e.symm_apply_apply _

def primeRestrict (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime)
    (v:ℕ→ℕ) : P→ℕ :=
  fun p=>v (e.symm ⟨p.val,hp p.val p.property⟩)

theorem measurable_primeRestrict (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime) :
    Measurable (primeRestrict e P hp) := by
  apply Measurable.of_eval
  intro p
  exact measurable_pi_apply _

theorem geometric_restrict_law (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime) :
    (geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le)).map
      (primeRestrict e P hp) =
    geometricPrimeModel (fun p:P=>p.val) (fun p=>(hp p.val p.property).two_le) := by
  let I : Set ℕ := {i | (e i).val∈P}
  let f : P ≃ I := primeSubIndex e P hp
  let m : ℕ→Measure ℕ := fun i=>geometricMeasure (primeParam (e i).val (e i).property.two_le)
  have he : primeRestrict e P hp = (fun x:I→ℕ=>fun p:P=>x (f p)) ∘ I.domRestrict := rfl
  rw [he,←Measure.map_map]
  · unfold geometricPrimeModel
    change ((Measure.infinitePi m).map I.domRestrict).map _=_
    rw [Measure.infinitePi_map_restrict']
    have H := Measure.infinitePi_map_piCongrLeft
      (fun p:P=>geometricMeasure (primeParam p.val (hp p.val p.property).two_le)) f.symm
    have Hm : (fun i:I=>m i.val) =
      fun i:I=>geometricMeasure (primeParam (f.symm i).val (hp (f.symm i).val (f.symm i).property).two_le) := by
      funext i
      rfl
    rw [Hm]
    have hfun : (fun (x:I→ℕ) (p:P)=>x (f p)) =
        (MeasurableEquiv.piCongrLeft (fun _ : P=>ℕ) f.symm : (I→ℕ)→(P→ℕ)) := by
      funext x p
      simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply]
    rw [hfun]
    exact H
  · exact Measurable.of_eval (fun p=>measurable_pi_apply _)
  · fun_prop

theorem tail_prime_witness_ae (e:ℕ≃Nat.Primes) (H:ℕ) (_hH:2≤H) (c η:ℝ)
    (hsmall:∀ ε:ℝ,0<ε→∃ t:ℝ,eventProb (noShiftedWitness (tailPrimes H t) c η)<ε) :
    ∀ᵐ v ∂geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le),
      ∃ t:ℝ,∃ a∈maskCenters (selectedExp (primeRestrict e (tailPrimes H t)
        (fun _p hp=>(mem_tailPrimes.mp hp).1) v)), |a-c|≤η := by
  classical
  let μ:=geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le)
  let Bad : Set (ℕ→ℕ) := {v|¬∃t:ℝ,∃ a∈maskCenters (selectedExp (primeRestrict e (tailPrimes H t)
        (fun _p hp=>(mem_tailPrimes.mp hp).1) v)), |a-c|≤η}
  rw [ae_iff]
  change μ Bad=0
  by_contra hn
  have hm : 0<μ.real Bad := ENNReal.toReal_pos hn (measure_ne_top μ _)
  obtain ⟨t,ht⟩:=hsmall (μ.real Bad/2) (by positivity)
  let P:=tailPrimes H t
  let hp : ∀ p∈P,p.Prime := fun _p hp=>(mem_tailPrimes.mp hp).1
  let A : Set (P→ℕ) := {v|selectedExp v∈noMaskWitness c η}
  have hsub : Bad⊆primeRestrict e P hp ⁻¹' A := by
    intro v hv
    change ¬∃ a∈maskCenters (selectedExp (primeRestrict e P hp v)),|a-c|≤η
    intro h
    exact hv ⟨t,h⟩
  have hm' := measureReal_mono (μ:=μ) hsub (measure_ne_top _ _)
  have H := geometric_restrict_law e P hp
  have he : μ.real (primeRestrict e P hp ⁻¹' A)=
      (geometricPrimeModel (fun p:P=>p.val) (fun p=>(hp p.val p.property).two_le)).real A := by
    rw [measureReal_def,measureReal_def,←H,Measure.map_apply (measurable_primeRestrict e P hp) MeasurableSet.of_discrete]
  rw [he,finite_geometric_no_witness] at hm'
  change eventProb (noShiftedWitness P c η)<μ.real Bad/2 at ht
  linarith

def TailWitness (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (H p:ℕ) : Prop :=
  ∃ t:ℝ,∃ a∈maskCenters (selectedExp (primeRestrict e (tailPrimes H t)
    (fun _p hp=>(mem_tailPrimes.mp hp).1) v)), |a-Real.log p|≤Real.log 2/4

theorem all_tail_witness_ae (e:ℕ≃Nat.Primes)
    (hsmall:∀ H p:ℕ,2≤H→2≤p→∀ ε:ℝ,0<ε→
      ∃ t:ℝ,eventProb (noShiftedWitness (tailPrimes H t) (Real.log p) (Real.log 2/4))<ε) :
    ∀ᵐ v ∂geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le),
      ∀ H p:ℕ,2≤H→2≤p→TailWitness e v H p := by
  apply ae_all_iff.2
  intro H
  apply ae_all_iff.2
  intro p
  by_cases hH:2≤H
  · by_cases hp:2≤p
    · filter_upwards [tail_prime_witness_ae e H hH (Real.log p) (Real.log 2/4) (hsmall H p hH hp)] with v hv
      intro _ _
      exact hv
    · exact Filter.Eventually.of_forall (fun _ _ hp'=>False.elim (hp hp'))
  · exact Filter.Eventually.of_forall (fun _ hH'=>False.elim (hH hH'))

theorem primeRestrict_stable (e:ℕ≃Nat.Primes) (H:ℕ) (t:ℝ) (v w:ℕ→ℕ)
    (hEq:∀ i:ℕ,H<(e i).val→v i=w i) :
    primeRestrict e (tailPrimes H t) (fun _p hp=>(mem_tailPrimes.mp hp).1) v =
    primeRestrict e (tailPrimes H t) (fun _p hp=>(mem_tailPrimes.mp hp).1) w := by
  funext p
  let q : Nat.Primes := ⟨p.val,(mem_tailPrimes.mp p.property).1⟩
  apply hEq
  have E := congrArg (fun q:Nat.Primes=>q.val) (e.apply_symm_apply q)
  have H' := (mem_tailPrimes.mp p.property).2.1
  change H<(e (e.symm q)).val
  rw [E]
  exact H'

theorem tailWitness_stable (e:ℕ≃Nat.Primes) (H p:ℕ) (v w:ℕ→ℕ)
    (hEq:∀ i:ℕ,H<(e i).val→v i=w i) (h:TailWitness e v H p) :
    TailWitness e w H p := by
  obtain ⟨t,a,ha,hd⟩:=h
  refine ⟨t,a,?_,hd⟩
  rw [←primeRestrict_stable e H t v w hEq]
  exact ha

#print axioms all_tail_witness_ae
#print axioms tailWitness_stable
#print axioms geometric_restrict_law
#print axioms tail_prime_witness_ae
end
end Occupancy

