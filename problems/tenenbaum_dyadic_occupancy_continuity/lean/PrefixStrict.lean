module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixModel
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.TailFinal
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Witness
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.ExponentMonotonic
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FairCell
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Topology
open Filter Set Finset
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

theorem exponentAt_prime (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (p:ℕ) (hp:p.Prime) :
    exponentAt e v p=v (e.symm (⟨p,hp⟩:Nat.Primes)) := by
  simp [exponentAt,hp]

theorem exponentAt_index (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (i:ℕ) :
    exponentAt e v (e i).val=v i := by
  rw [exponentAt_prime e v _ (e i).property]
  change v (e.symm (e i))=v i
  rw [e.symm_apply_apply]

theorem selected_tail_product_divides (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (H:ℕ) (t:ℝ)
    (Y:ℕ) (hY:⌊Real.exp t⌋₊≤Y) :
    (∏ i∈selectedExp (primeRestrict e (tailPrimes H t) (fun _p hp=>(mem_tailPrimes.mp hp).1) v),i.val) ∣
      cutoffModel e Y v := by
  classical
  let P:=tailPrimes H t
  let K:=selectedExp (primeRestrict e P (fun _p hp=>(mem_tailPrimes.mp hp).1) v)
  change (∏ i∈K,i.val)∣_
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ j _ hne
    change IsRelPrime i.val j.val
    rw [←Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (mem_tailPrimes.mp i.property).1 (mem_tailPrimes.mp j.property).1).mpr
      (fun he=>hne (Subtype.ext he))
  · intro i hi
    have hp := (mem_tailPrimes.mp i.property).1
    have hlog := (mem_tailPrimes.mp i.property).2.2
    have hle : i.val≤Y := ((Nat.le_floor_iff (Real.exp_pos _).le).2
      ((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).1 hlog)).trans hY
    have hmem : i.val∈Y.primesLE := Nat.mem_primesLE.mpr ⟨hle,hp⟩
    have hexp : 0<exponentAt e v i.val := by
      have hh := (Finset.mem_filter.mp hi).2
      rwa [exponentAt_prime e v _ hp]
    exact (dvd_pow_self _ hexp.ne').trans (Finset.dvd_prod_of_mem (fun p=>p^exponentAt e v p) hmem)

def prefixRemainder (e:ℕ≃Nat.Primes) (Y y:ℕ) (v:ℕ→ℕ) : ℕ :=
  ∏ p∈y.primesLE\Y.primesLE,p^exponentAt e v p

theorem cutoff_prefix_split (e:ℕ≃Nat.Primes) (Y y:ℕ) (v:ℕ→ℕ) (hY:Y≤y) :
    cutoffModel e y v=cutoffModel e Y v*prefixRemainder e Y y v ∧
    0<prefixRemainder e Y y v ∧ (cutoffModel e Y v).Coprime (prefixRemainder e Y y v) := by
  have hs : Y.primesLE⊆y.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hY,Nat.prime_of_mem_primesLE hp⟩
  refine ⟨?_,?_,?_⟩
  · unfold cutoffModel prefixRemainder
    rw [mul_comm,Finset.prod_sdiff hs]
  · unfold prefixRemainder
    exact Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).pos _)
  · unfold cutoffModel prefixRemainder
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1) (fun h=>(Finset.mem_sdiff.mp hq).2 (h ▸ hp))

theorem cutoff_absent_coprime (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (i y:ℕ) (hv:v i=0) :
    (cutoffModel e y v).Coprime (e i).val := by
  unfold cutoffModel
  apply Nat.Coprime.prod_left
  intro q hq
  by_cases he : q=(e i).val
  · rw [he,exponentAt_index,hv,pow_zero]
    exact Nat.coprime_one_left _
  · simpa only [pow_one] using Nat.coprime_pow_primes (exponentAt e v q) 1
      (Nat.prime_of_mem_primesLE hq) (e i).property he

def insertExponent (v:ℕ→ℕ) (i:ℕ) : ℕ→ℕ := fun j=>if j=i then 1 else v j

theorem cutoff_insert (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (i y:ℕ) (hv:v i=0)
    (hy:(e i).val≤y) :
    cutoffModel e y (insertExponent v i)=cutoffModel e y v*(e i).val := by
  classical
  let p:ℕ:=(e i).val
  have hp:p.Prime := (e i).property
  have hmem : p∈y.primesLE := Nat.mem_primesLE.mpr ⟨hy,hp⟩
  have he : exponentAt e (insertExponent v i) p=1 := by
    change exponentAt e (insertExponent v i) (e i).val=1
    rw [exponentAt_index]
    simp [insertExponent]
  have hvp : exponentAt e v p=0 := by
    change exponentAt e v (e i).val=0
    rw [exponentAt_index,hv]
  have heq : ∀ q∈y.primesLE.erase p,
      q^exponentAt e (insertExponent v i) q=q^exponentAt e v q := by
    intro q hq
    have hq' := Finset.mem_erase.mp hq
    have hqp:=Nat.prime_of_mem_primesLE hq'.2
    rw [exponentAt_prime e _ _ hqp,exponentAt_prime e _ _ hqp]
    have hn : e.symm (⟨q,hqp⟩:Nat.Primes)≠i := by
      intro h
      have H:=congrArg (fun x:ℕ=>(e x).val) h
      have H' := congrArg (fun q:Nat.Primes=>q.val) (e.apply_symm_apply (⟨q,hqp⟩:Nat.Primes))
      exact hq'.1 (H'.symm.trans H)
    simp [insertExponent,hn]
  unfold cutoffModel
  rw [←Finset.prod_erase_mul _ _ hmem,←Finset.prod_erase_mul _ _ hmem,he,hvp,pow_one,pow_zero,mul_one]
  rw [Finset.prod_congr rfl heq]

/-- A finite signed-ratio witness makes a previously absent prime insertion
strict at every positive limiting occupancy. -/
theorem limit_insert_strict (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (i H:ℕ) (hv:v i=0)
    (hTail:TailWitness e v H (e i).val) (hz:0<limitOccupancy e v) :
    limitOccupancy e (insertExponent v i)<limitOccupancy e v := by
  classical
  let p := (e i).val
  have hp : p.Prime := (e i).property
  obtain ⟨t,d,d',hd,hd',_,hdiv,hclose⟩:=tailWitness_divisors e v H p hTail
  let Y:=max p (⌊Real.exp t⌋₊+1)
  let m:=cutoffModel e Y v
  have hm:0<m := cutoffModel_pos e Y v
  have hProd : d*d'∣m := hdiv.trans (selected_tail_product_divides e v H t Y (by dsimp [Y];omega))
  have hdM : d∈m.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_right d d').trans hProd,hm.ne'⟩
  have hd'M : d'∈m.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_left d' d).trans hProd,hm.ne'⟩
  have Hlog : |Real.log ((d':ℝ)/d)-Real.log p|≤Real.log 2/4 := by
    rw [Real.log_div (by exact_mod_cast hd'.ne') (by exact_mod_cast hd.ne')]
    exact hclose
  obtain ⟨u,hu⟩:=witness_overlap m p d d' hdM hd'M (log_ratio_to_dyadic p d d' hd hd' Hlog)
  let r : ℕ→ℕ := fun j=>prefixRemainder e Y (Y+j) v
  have hsplit : ∀ j,cutoffModel e (Y+j) v=m*r j := fun j=>(cutoff_prefix_split e Y (Y+j) v (by omega)).1
  have hr : ∀ j,0<r j := fun j=>(cutoff_prefix_split e Y (Y+j) v (by omega)).2.1
  have hcop : ∀ j,m.Coprime (r j) := fun j=>(cutoff_prefix_split e Y (Y+j) v (by omega)).2.2
  have hpc : ∀ j,(m*r j).Coprime p := by
    intro j
    rw [←hsplit]
    exact cutoff_absent_coprime e v i _ hv
  have hsplit' : ∀ j,cutoffModel e (Y+j) (insertExponent v i)=m*r j*p := by
    intro j
    rw [cutoff_insert e v i _ hv (by dsimp [p,Y];omega),hsplit]
  have ht : Tendsto (fun j:ℕ=>Y+j) atTop atTop := by
    apply tendsto_atTop_mono (fun j:ℕ=>show j≤Y+j by omega) tendsto_id
  have hlim : Tendsto (fun j=>occupancy (m*r j)) atTop (𝓝 (limitOccupancy e v)) := by
    have hh := (cutoffOccupancy_tendsto e v).comp ht
    simpa [Function.comp_def,cutoffOccupancy,hsplit] using hh
  have hlim' : Tendsto (fun j=>occupancy (m*r j*p)) atTop (𝓝 (limitOccupancy e (insertExponent v i))) := by
    have hh := (cutoffOccupancy_tendsto e (insertExponent v i)).comp ht
    simpa [Function.comp_def,cutoffOccupancy,hsplit'] using hh
  exact limiting_insertion_strict m p r hm hr hp hcop hpc u (1/2) (by norm_num) (by norm_num)
    hu _ _ hz hlim hlim'

theorem finiteStrict_of_tail (e:ℕ≃Nat.Primes) (base:ℕ→ℕ)
    (htail:∀ H p:ℕ,2≤H→2≤p→TailWitness e base H p) :
    FiniteStrict (limitOccupancy e) base := by
  classical
  intro J v w hbase hle hne habsent hz
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
  have hvi := habsent i hi
  let H := max 2 (J.sup (fun j=>(e j).val))
  have heq : ∀ j:ℕ,H<(e j).val→base j=v j := by
    intro j hj
    have hnj : j∉J := by
      intro hJ
      have HH:=Finset.le_sup (f:=fun j=>(e j).val) hJ
      exact (not_lt_of_ge (HH.trans (le_max_right _ _))) hj
    exact (hbase j hnj).1.symm
  have hT := tailWitness_stable e H (e i).val base v heq (htail H _ (le_max_left _ _) (e i).property.two_le)
  have hstrict := limit_insert_strict e v i H hvi hT hz
  have hins : ∀ j,insertExponent v i j≤w j := by
    intro j
    by_cases hj:j=i
    · subst j
      simp [insertExponent]
      have H := hle i
      omega
    · simp [insertExponent,hj,hle]
  exact lt_of_le_of_lt (limitOccupancy_exp_anti e (insertExponent v i) w hins) hstrict

theorem finiteStrict_ae (hM:MertensRecipQuant) (e:ℕ≃Nat.Primes) :
    ∀ᵐ v ∂geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le),
      FiniteStrict (limitOccupancy e) v := by
  filter_upwards [all_prime_tail_witnesses hM e] with v hv
  exact finiteStrict_of_tail e v hv

#print axioms limit_insert_strict
#print axioms finiteStrict_ae
end
end Occupancy

