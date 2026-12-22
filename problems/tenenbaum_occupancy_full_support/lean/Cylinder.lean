module

public import problems.tenenbaum_occupancy_full_support.lean.LowerGeometry
public import problems.tenenbaum_occupancy_full_support.lean.Width
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
open Occupancy MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal BigOperators Topology
namespace OccupancySupport
noncomputable section
set_option maxHeartbeats 600000

def prefixIndices (e:ℕ≃Nat.Primes) (H:ℕ) : Finset ℕ :=
  H.primesLE.attach.image (fun p=>e.symm ⟨p.val,Nat.prime_of_mem_primesLE p.property⟩)

theorem mem_prefixIndices (e:ℕ≃Nat.Primes) (H i:ℕ) :
    i∈prefixIndices e H ↔ (e i).val≤H := by
  constructor
  · intro hi
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hi
    let q : Nat.Primes := ⟨p.val,Nat.prime_of_mem_primesLE p.property⟩
    have he : e (e.symm q)=e i := congrArg e hp
    have hp' : p.val=(e i).val := congrArg Subtype.val ((e.apply_symm_apply q).symm.trans he)
    exact hp' ▸ Nat.le_of_mem_primesLE p.property
  · intro hi
    let p : H.primesLE := ⟨(e i).val,Nat.mem_primesLE.mpr ⟨hi,(e i).property⟩⟩
    refine Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,?_⟩
    change e.symm (e i)=i
    exact e.symm_apply_apply _

def prefixCell (e:ℕ≃Nat.Primes) (H m:ℕ) : Set (ℕ→ℕ) :=
  {v | ∀ i∈prefixIndices e H, v i=m.factorization (e i).val}

theorem prefixCell_positive (e:ℕ≃Nat.Primes) (H m:ℕ) :
    fullModel e (prefixCell e H m) ≠ 0 := by
  have he : prefixCell e H m = Set.pi (↑(prefixIndices e H):Set ℕ)
      (fun i=>{m.factorization (e i).val}) := by ext v; rfl
  rw [he]
  let mu : ℕ→Measure ℕ := fun i=>geometricMeasure (primeParam (e i).val (e i).property.two_le)
  change (Measure.infinitePi mu) (Set.pi (↑(prefixIndices e H):Set ℕ) (fun i=>{m.factorization (e i).val})) ≠ 0
  have H := Measure.infinitePi_pi (μ:=mu) (s:=prefixIndices e H) (t:=fun i=>{m.factorization (e i).val}) (fun i _=>measurableSet_singleton _)
  rw [H]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi hzero
  have h := geometric_singleton_real (e i).val (e i).property.two_le (m.factorization (e i).val)
  change geometricMeasure (primeParam (e i).val (e i).property.two_le) {m.factorization (e i).val}=0 at hzero
  unfold Measure.real at h
  rw [hzero,ENNReal.toReal_zero] at h
  have hp : (2:ℝ)≤(e i).val := by exact_mod_cast (e i).property.two_le
  have hp' : 0<1-(1:ℝ)/(e i).val := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by linarith)).mpr
    linarith
  have hpdiv : 0<(1:ℝ)/(e i).val := div_pos (by norm_num) (by linarith)
  have hprod := mul_pos hp' (pow_pos hpdiv (m.factorization (e i).val))
  exact hprod.ne' h.symm

theorem prefixCell_realizes (e:ℕ≃Nat.Primes) (H m:ℕ) (hm:0<m) (hHm:m≤H)
    (v:ℕ→ℕ) (hv:v∈prefixCell e H m) : cutoffModel e H v=m := by
  unfold cutoffModel
  have he : (∏ p∈H.primesLE,p^exponentAt e v p) = (∏ p∈H.primesLE,p^m.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hP := Nat.prime_of_mem_primesLE hp
    rw [exponentAt_prime e v p hP]
    let q : Nat.Primes := ⟨p,hP⟩
    have hq : (e (e.symm q)).val=p := congrArg Subtype.val (e.apply_symm_apply q)
    have hvi := hv (e.symm q) ((mem_prefixIndices e H _).mpr (by rw [hq];exact Nat.le_of_mem_primesLE hp))
    rw [hq] at hvi
    exact congrArg (fun k:ℕ=>p^k) hvi
  rw [he]
  trans (∏ p∈m.primeFactors,p^m.factorization p)
  rotate_left
  · exact (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  symm
  apply Finset.prod_subset
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).trans hHm,Nat.prime_of_mem_primeFactors hp⟩
  · intro p hp hnot
    rw [show m.factorization p=0 by
      by_contra hne
      exact hnot (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)]
    simp

def extendTail (e:ℕ≃Nat.Primes) (H:ℕ) (v:{i : ℕ // i∉prefixIndices e H}→ℕ) : ℕ→ℕ :=
  fun i=>if hi:i∉prefixIndices e H then v ⟨i,hi⟩ else 0

theorem extendTail_measurable (e:ℕ≃Nat.Primes) (H:ℕ) : Measurable (extendTail e H) := by
  apply Measurable.of_eval
  intro i
  by_cases hi:i∉prefixIndices e H
  · simpa [extendTail,hi] using (measurable_pi_apply (⟨i,hi⟩:{i : ℕ // i∉prefixIndices e H}))
  · simp [extendTail,hi,measurable_const]

theorem prefix_tail_positive (e:ℕ≃Nat.Primes) (H m:ℕ)
    (A:Set (ℕ→ℕ)) (hA:MeasurableSet A)
    (hdep:∀ v w:ℕ→ℕ,(∀ i,H<(e i).val→v i=w i)→(v∈A ↔ w∈A))
    (hpos:fullModel e A ≠ 0) : fullModel e (prefixCell e H m ∩ A) ≠ 0 := by
  let S : Set ℕ := ↑(prefixIndices e H)
  let T : Set ℕ := Sᶜ
  let f : (ℕ→ℕ)→(S→ℕ) := fun v i=>v i
  let g : (ℕ→ℕ)→(T→ℕ) := fun v i=>v i
  let B : Set (S→ℕ) := {fun i:S=>m.factorization (e i).val}
  let C : Set (T→ℕ) := extendTail e H ⁻¹' A
  have hB : f ⁻¹' B=prefixCell e H m := by
    ext v
    constructor
    · intro hv i hi
      have he : f v=(fun i:S=>m.factorization (e i).val) := hv
      exact congrFun he ⟨i,hi⟩
    · intro hv
      change f v=(fun i:S=>m.factorization (e i).val)
      funext i
      exact hv i i.property
  have hC : g ⁻¹' C=A := by
    ext v
    change extendTail e H (g v)∈A ↔ v∈A
    apply hdep
    intro i hi
    have hpi : i∉prefixIndices e H := by
      intro hh
      exact (not_le_of_gt hi) ((mem_prefixIndices e H i).mp hh)
    simp [extendTail,hpi,g]
  have hi : iIndepFun (fun i:ℕ=>fun v:ℕ→ℕ=>v i) (fullModel e) := by
    unfold fullModel geometricPrimeModel
    exact iIndepFun_infinitePi (X:=fun _ n:ℕ=>n) (fun _=>measurable_id)
  have hind := hi.indepFun_set S T (by exact disjoint_compl_right) (fun _=>measurable_pi_apply _)
  have Hmul := hind.measure_inter_preimage_eq_mul B C (measurableSet_singleton _)
    (hA.preimage (extendTail_measurable e H))
  change fullModel e (f ⁻¹' B ∩ g ⁻¹' C)=fullModel e (f ⁻¹' B)*fullModel e (g ⁻¹' C) at Hmul
  rw [hB,hC] at Hmul
  rw [Hmul]
  exact mul_ne_zero (prefixCell_positive e H m) hpos

#print axioms prefixCell_realizes
#print axioms prefix_tail_positive
end
end OccupancySupport
