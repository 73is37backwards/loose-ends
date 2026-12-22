module
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerLikelihood
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixStrict
@[expose] public section
open Finset MeasureTheory ErdosHall Filter ProbabilityTheory
open scoped BigOperators Classical ENNReal Topology
namespace Occupancy
noncomputable section

def maskProduct {P:Finset ℕ} (A:Finset P) : ℕ := ∏ i∈A,i.val

theorem maskProduct_pos {P:Finset ℕ} (hp:∀i:P,i.val.Prime) (A:Finset P) :
    0<maskProduct A := prod_pos (fun i _=>(hp i).pos)

theorem maskProduct_divisors_card {P:Finset ℕ} (hp:∀i:P,i.val.Prime) (A:Finset P) :
    (maskProduct A).divisors.card=2^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [maskProduct]
  | insert i A hi ih =>
    have hcop : i.val.Coprime (maskProduct A) := by
      unfold maskProduct
      apply Nat.Coprime.prod_right
      intro j hj
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun he=>hi (Subtype.ext he ▸ hj))
    rw [maskProduct,prod_insert hi,show ∏ j∈A,j.val=maskProduct A from rfl,divisor_count_mul hcop,ih]
    rw [(hp i).divisors,card_insert_of_notMem,card_singleton,card_insert_of_notMem hi,pow_succ]
    · ring
    · simpa [eq_comm] using (hp i).ne_one

theorem maskProduct_log {P:Finset ℕ} (hp:∀i:P,i.val.Prime) (A:Finset P) :
    Real.log (maskProduct A:ℝ)=∑i∈A,Real.log i.val := by
  unfold maskProduct
  rw [Nat.cast_prod,Real.log_prod]
  intro i _
  exact_mod_cast (hp i).ne_zero

theorem occupancy_span_bound {n:ℕ} (hn:0<n) :
    occupancy n≤(1+Real.logb 2 n)/(n.divisors.card:ℝ) := by
  unfold occupancy length
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : cover 1 (divisorCenters n)⊆Set.Ico 0 (Real.logb 2 (n:ℝ)+1) := by
    intro x hx
    obtain ⟨a,ha,hax,hx⟩:=cover_mem.mp hx
    obtain ⟨d,hd,rfl⟩:=mem_image.mp ha
    have hdpos : 0<d:=Nat.pos_of_mem_divisors hd
    have hdn:d≤n:=Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
    have hl:0≤Real.logb 2 (d:ℝ):=Real.logb_nonneg (by norm_num) (by exact_mod_cast hdpos)
    have hu:Real.logb 2 (d:ℝ)≤Real.logb 2 (n:ℝ):=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hdpos) (by exact_mod_cast hdn)
    exact ⟨hl.trans hax,by linarith⟩
  have H := measureReal_mono (μ:=volume) hs (by simp)
  have hl : 0≤Real.logb 2 (n:ℝ):=Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rw [Real.volume_real_Ico_of_le (by linarith),sub_zero] at H
  linarith

theorem occupancy_mask_bound {P:Finset ℕ} (hp:∀i:P,i.val.Prime) (A:Finset P) :
    occupancy (maskProduct A)≤(1+(∑i∈A,Real.log i.val)/Real.log 2)/(2:ℝ)^A.card := by
  have H:=occupancy_span_bound (maskProduct_pos hp A)
  rw [maskProduct_divisors_card hp A,Nat.cast_pow,Nat.cast_ofNat,Real.logb,maskProduct_log hp A] at H
  exact H

theorem fullModel_mask_event (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime)
    (E:Set (Finset P)) :
    (fullModel e).real {v|selectedExp (primeRestrict e P hp v)∈E}=
      eventProb (univ.filter (fun ω:PrimeBits P=>selectedIndices ω∈E)) := by
  have H:=geometric_restrict_law e P hp
  have he: (fullModel e).real {v|selectedExp (primeRestrict e P hp v)∈E}=
      (geometricPrimeModel (fun i:P=>i.val) (fun i=>(hp i.val i.property).two_le)).real
        {v|selectedExp v∈E} := by
    rw [measureReal_def,measureReal_def,←H,Measure.map_apply (measurable_primeRestrict e P hp) MeasurableSet.of_discrete]
    rfl
  rw [he,finite_mask_event]

theorem limit_le_maskProduct (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime)
    (v:ℕ→ℕ) (A:Finset P)
    (hA:A⊆selectedExp (primeRestrict e P hp v)) :
    limitOccupancy e v≤occupancy (maskProduct A) := by
  let Y:=P.sup id
  have hP:P⊆Y.primesLE:=fun p h=>Nat.mem_primesLE.mpr ⟨show p≤P.sup id from le_sup (f:=id) h,hp p h⟩
  let S:=A.image (fun i:P=>i.val)
  have hS:S⊆Y.primesLE:=by
    intro p hp'
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hp'
    exact hP i.property
  have hsub : ∀p∈Y.primesLE,(if p∈S then 1 else 0)≤exponentAt e v p := by
    intro p h
    split_ifs with h'
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp h'
      have hx:= (mem_filter.mp (hA hi)).2
      rw [exponentAt_prime e v _ (hp i.val i.property)]
      exact hx
    · exact Nat.zero_le _
  have H:=product_occupancy_anti Y.primesLE (fun _ h=>Nat.prime_of_mem_primesLE h)
    (fun p=>if p∈S then 1 else 0) (exponentAt e v) hsub 1 (by decide)
    (fun _ _=>Nat.coprime_one_left _)
  have hprod:(∏ p∈Y.primesLE,p^(if p∈S then 1 else 0))=maskProduct A := by
    calc
      _ = ∏ p∈Y.primesLE,if p∈S then p else 1 := by
        apply prod_congr rfl
        intro p _
        split_ifs <;> simp
      _ = ∏ p∈Y.primesLE.filter (·∈S),p := by rw [prod_filter]
      _ = ∏ p∈S,p := by
        rw [show Y.primesLE.filter (·∈S)=S from
          Finset.ext fun p=>⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨hS h,h⟩⟩]
      _ = maskProduct A := by
        unfold S maskProduct
        rw [prod_image]
        exact fun i _ j _ he=>Subtype.ext he
  rw [one_mul,one_mul,hprod] at H
  have hlim : limitOccupancy e v≤cutoffOccupancy e Y v :=
    ciInf_le ⟨0,fun _ ⟨y,hy⟩=>hy ▸ occupancy_nonneg _⟩ Y
  exact hlim.trans H

/-- Any event on finite prime masks implying a small squarefree subproduct
is a lower bound for the complete limiting CDF. The exponents of all
other primes and all further powers are unrestricted. -/
theorem cdf_lower_from_mask_event (e:ℕ≃Nat.Primes) (P:Finset ℕ) (hp:∀p∈P,p.Prime)
    (E:Set (Finset P)) (z:ℝ)
    (hE:∀ A∈E,∃ B⊆A,occupancy (maskProduct B)≤z) :
    eventProb (univ.filter (fun ω:PrimeBits P=>selectedIndices ω∈E))≤
      (occupancyLaw e).real (Set.Iic z) := by
  rw [←fullModel_mask_event e P hp E]
  have hsub : {v|selectedExp (primeRestrict e P hp v)∈E}⊆
      (limitOccupancy e) ⁻¹' Set.Iic z := by
    intro v hv
    obtain ⟨B,hB,hz⟩:=hE _ hv
    exact (limit_le_maskProduct e P hp v B hB).trans hz
  have H := measureReal_mono (μ:=fullModel e) hsub (measure_ne_top _ _)
  have he : (occupancyLaw e).real (Set.Iic z) = (fullModel e).real (limitOccupancy e ⁻¹' Set.Iic z) := by
    rw [occupancyLaw,measureReal_def,measureReal_def,Measure.map_apply (limitOccupancy_measurable e) measurableSet_Iic]
  rw [he]
  exact H

#print axioms cdf_lower_from_mask_event
#print axioms occupancy_mask_bound
#print axioms fullModel_mask_event
#print axioms limit_le_maskProduct
end
end Occupancy

