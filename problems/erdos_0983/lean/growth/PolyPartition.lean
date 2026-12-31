module
public import problems.erdos_0983.lean.growth.SharpPartition
public import problems.erdos_0983.lean.growth.TwoBandGate
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- The number of rough prime factors is bounded by the product constraint. -/
theorem rough_support_card_bound {a n y D : ℕ} (ha : a∈Icc 1 n)
    (hpow : n<(y+1)^(D+1)) : (twoSupport y a).card≤D := by
  have hsub : twoSupport y a⊆a.primeFactors := (erase_subset _ _).trans (filter_subset _ _)
  have hp : (y+1)^(twoSupport y a).card≤∏ p∈twoSupport y a,p := by
    rw [←prod_const]
    exact prod_le_prod (fun p hp=>by have H := (mem_filter.mp (mem_erase.mp hp).2).2.1; omega)
  have H := hp.trans ((prod_le_prod_of_subset_of_one_le hsub (fun p hp _=>(Nat.prime_of_mem_primeFactors hp).one_lt.le)).trans
    ((Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2))
  by_contra! h
  have J := Nat.pow_le_pow_right (show 0<y+1 by omega) (show D+1≤(twoSupport y a).card by omega)
  omega

theorem omega_card_bound {a n : ℕ} (ha : a∈Icc 1 n) : a.primeFactors.card≤Nat.log 2 n := by
  have hprod : 2^a.primeFactors.card≤∏ p∈a.primeFactors,p := by
    rw [←prod_const]
    exact prod_le_prod (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
  have hpow := hprod.trans ((Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2)
  exact (Nat.le_log_iff_pow_le (by decide : 1<2) (by have := (mem_Icc.mp ha).1; have := (mem_Icc.mp ha).2; omega)).mpr hpow

/-- Partition the two-rough case simultaneously by the dyadic bands of both
largest prime factors and by the exact size of the remaining rough support. -/
theorem poly_two_class_partition {A C:Finset ℕ} {n y B D u m r:ℕ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A) (hy:2≤y) (hm:0<m)
    (hc:∀ a∈C,y<secondPrime a ∧ a.maxPrimeFac≤B ∧ a.primeFactors.card≤u ∧ (twoSupport y a).card≤D)
    (hsize:m*(D+1)*(Nat.log 2 n+1)^2≤C.card)
    (hband:∀ P Q d:ℕ,∀ C':Finset ℕ,0<P→0<Q→Q≤P→P≤B→y<2*Q→d≤D→C'⊆A→m≤C'.card→
      (∀ a∈C',y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
        Q≤secondPrime a ∧ secondPrime a<2*Q ∧ a.primeFactors.card≤u ∧ (twoSupport y a).card=d)→Witness A r) :
    Witness A r := by
  classical
  obtain ⟨P,Q,C',hP,hQ,hQP,hPB,hyQ,hCC',hmC',hC'band⟩ :=
    two_band_class (hCA.trans hA) hy (show 0<m*(D+1) by positivity)
      (fun a ha=>⟨(hc a ha).1,(hc a ha).2.1,(hc a ha).2.2.1⟩) hsize
  let I := range (D+1)
  have hI : 0<I.card := by simp [I]
  have hmap : ∀ a∈C',(twoSupport y a).card∈I := fun a ha=>mem_range.mpr (by have := (hc a (hCC' ha)).2.2.2; omega)
  have hmI : m*I.card≤C'.card := by simpa [I] using hmC'
  obtain ⟨d,hd,hdc⟩ := band_cell C' I (fun a=>(twoSupport y a).card) m hm hI hmap hmI
  let C'' := C'.filter (fun a=>(twoSupport y a).card=d)
  have hC''C' : C''⊆C' := filter_subset _ _
  have hdD : d≤D := by have H := mem_range.mp hd; omega
  apply hband P Q d C'' hP hQ hQP hPB hyQ hdD (hC''C'.trans (hCC'.trans hCA)) hdc
  intro a ha
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hC'band a (hC''C' ha)
  exact ⟨h1,h2,h3,h4,h5,h6,(mem_filter.mp ha).2⟩

/-- Source partition with explicit high-prime and two-rough branch proofs.
The high-prime interface can use either fixed cofactors or the stronger
paired-secondary-prime graph argument. -/
theorem poly_partition_gate {n k t y B D u m r:ℕ}
    (hy:2≤y) (hB:0<B) (_hBn:B≤n) (hm:0<m)
    (hsize:n.primeCounting+t≤k)
    (homega:∀ a∈Icc 1 n,a.primeFactors.card≤u)
    (hrough:∀ a∈Icc 1 n,(twoSupport y a).card≤D)
    (hbandCount:m*(D+1)*(Nat.log 2 n+1)^2≤t/16)
    (hlabel:2*(B+1)≤m) (hone:2*(B+1)*r^2<m^2)
    (hcover:y+(r/2+1)≤r) (hsmooth:r<t/4) (hrn:r≤n.primeCounting)
    (hhigh:∀ A C:Finset ℕ,A⊆Icc 1 n→C⊆A→
      (∀ a∈C,B<a.maxPrimeFac ∧ a.primeFactors.card≤u)→
      (C.image Nat.maxPrimeFac).card+t/4≤C.card→Witness A r)
    (hband:∀ P Q d:ℕ,∀ A C:Finset ℕ,0<P→0<Q→Q≤P→P≤B→y<2*Q→d≤D→
      A⊆Icc 1 n→C⊆A→m≤C.card→
      (∀ a∈C,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
        Q≤secondPrime a ∧ secondPrime a<2*Q ∧ a.primeFactors.card≤u ∧ (twoSupport y a).card=d)→Witness A r) :
    Universal k n r := by
  classical
  intro A hA hAcard
  let Hi := A.filter (fun a=>B<a.maxPrimeFac)
  let Lo := A.filter (fun a=>¬B<a.maxPrimeFac)
  have hHiA : Hi⊆A := filter_subset _ _
  have hLoA : Lo⊆A := filter_subset _ _
  have hdec : Hi.card+Lo.card=k := by
    rw [←hAcard]; exact card_filter_add_card_filter_not (s:=A) _
  have hHi : ∀ a∈Hi,B<a.maxPrimeFac := fun a ha=>(mem_filter.mp ha).2
  have hHiLabels := high_labels_bound (C:=Hi) (hHiA.trans hA) hB hHi
  by_cases hHiSize : (Hi.image Nat.maxPrimeFac).card+t/4≤Hi.card
  · exact hhigh A Hi hA hHiA (fun a ha=>⟨hHi a ha,homega a (hA (hHiA ha))⟩) hHiSize
  have hLoSize : t/2≤Lo.card := by omega
  let Sm := Lo.filter (fun a=>a.maxPrimeFac≤y)
  let Ro := Lo.filter (fun a=>¬a.maxPrimeFac≤y)
  have hSmLo : Sm⊆Lo := filter_subset _ _
  have hRoLo : Ro⊆Lo := filter_subset _ _
  have hRoA : Ro⊆A := hRoLo.trans hLoA
  have hdec' : Sm.card+Ro.card=Lo.card := card_filter_add_card_filter_not (s:=Lo) _
  by_cases hSm : r<Sm.card
  · apply witness_of_small_cover hA (hSmLo.trans hLoA) hSm ((primesLE_card_le y).trans (by omega)) hrn
    intro a ha
    exact smooth_support (mem_Icc.mp (hA (hLoA (hSmLo ha)))).1 (mem_filter.mp ha).2
  have hRoSize : t/4≤Ro.card := by omega
  let One := Ro.filter (fun a=>secondPrime a≤y)
  let Two := Ro.filter (fun a=>¬secondPrime a≤y)
  have hOneRo : One⊆Ro := filter_subset _ _
  have hTwoRo : Two⊆Ro := filter_subset _ _
  have hOneA : One⊆A := hOneRo.trans hRoA
  have hTwoA : Two⊆A := hTwoRo.trans hRoA
  have hdec'' : One.card+Two.card=Ro.card := card_filter_add_card_filter_not (s:=Ro) _
  have hm1 : m≤m*(D+1)*(Nat.log 2 n+1)^2 := by
    calc
      m = m*1*1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (Nat.succ_le_of_lt (by positivity : 0<(Nat.log 2 n+1)^2))
  have hmt := hm1.trans hbandCount
  by_cases hOneSize : t/8≤One.card
  · apply one_rough_witness hA hOneA
      (fun a ha=>le_of_not_gt (mem_filter.mp (hRoLo (hOneRo ha))).2)
      (fun a ha=>(mem_filter.mp ha).2)
      (by omega) hlabel hone hcover hrn
  have hTwoSize : t/8≤Two.card := by omega
  apply poly_two_class_partition (B:=B) (u:=u) (D:=D) (m:=m) hA hTwoA hy hm ?_ (by omega) ?_
  · intro a ha
    exact ⟨lt_of_not_ge (mem_filter.mp ha).2,le_of_not_gt (mem_filter.mp (hRoLo (hTwoRo ha))).2,
      homega a (hA (hTwoA ha)),hrough a (hA (hTwoA ha))⟩
  · intro P Q d C hP hQ hQP hPB hyQ hd hCA hmC hc
    exact hband P Q d A C hP hQ hQP hPB hyQ hd hA hCA hmC hc

#print axioms rough_support_card_bound
#print axioms omega_card_bound
#print axioms poly_partition_gate
end Erdos983Intermediate.Growth
