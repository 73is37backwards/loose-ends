module
public import problems.erdos_0983.lean.growth.PolyPartition
public import problems.erdos_0983.lean.growth.SurplusAggregate
public import problems.erdos_0983.lean.growth.PairGraph
public import problems.erdos_0983.lean.growth.PolyScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

/-- Exact-cardinality rough support makes the sharper moment bound available. -/
theorem poly_weight_lower {n a y P Q d:ℕ} {K:ℝ}
    (ha:a∈Icc 1 n) (hy:2≤y) (hK:1≤K)
    (hP0:0<P) (hQ0:0<Q) (hrough:y<secondPrime a)
    (hP:P≤a.maxPrimeFac) (hQ:Q≤secondPrime a) (hq:secondPrime a<2*Q)
    (hd:(twoSupport y a).card=d) : polyWeight n P Q d K≤∏ p∈twoSupport y a,K/(p:ℝ) := by
  have hF : ∀ p∈twoSupport y a,0<(p:ℝ) ∧ (p:ℝ)≤2*(Q:ℝ) := by
    intro p hp
    obtain ⟨hpf,_,hne⟩ := mem_filter.mp (mem_erase.mp hp).2
    exact ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).pos,by exact_mod_cast (factor_le_secondPrime hpf hne).trans hq.le⟩
  have hsum : ∑ p∈twoSupport y a,log (p:ℝ)≤min (log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)) ((d:ℝ)*log (2*(Q:ℝ))) := by
    apply le_min (two_support_log_bound ha hy hrough hP0 hQ0 hP hQ)
    calc
      _ ≤ ∑ p∈twoSupport y a,log (2*(Q:ℝ)) := sum_le_sum (fun p hp=>Real.log_le_log (hF p hp).1 (hF p hp).2)
      _ = _ := by rw [sum_const,nsmul_eq_mul,hd]
  unfold polyWeight
  have heq : ∏ p∈twoSupport y a,K/(p:ℝ)=K^d*exp (-(∑ p∈twoSupport y a,log (p:ℝ))) := by
    rw [prod_div_distrib,prod_const,hd,Real.exp_neg,←Real.log_prod (fun p hp=>(hF p hp).1.ne'),
      Real.exp_log (prod_pos (fun p hp=>(hF p hp).1)),div_eq_mul_inv]
  rw [heq]
  gcongr

/-- Given the scalar density margin, the low two-prime class yields an exact
witness by capped surplus and disjoint-pair graph contraction. -/
theorem poly_low_witness {A C:Finset ℕ} {n y P Q d m D l R:ℕ} {K:ℝ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A)
    (hP:0<P) (hQ:0<Q) (hm:4*P≤m) (hsize:m≤C.card)
    (hband:∀ a∈C,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
      Q≤secondPrime a ∧ secondPrime a<2*Q ∧ (twoSupport y a).card=d)
    (hy:2≤y) (hK:1≤K) (hKy:K≤y) (hcap:4*d≤y/2)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hpaths:4*Q<(D/2)^l) (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y)
    (hrn:2*R≤n.primeCounting)
    (hmargin:((2*(2*D*(2*Q)+R+(4*l+2)):ℕ):ℝ)<
      (((m-2*P:ℕ):ℝ)*polyWeight n P Q d K)^2/(8*((2*P:ℕ):ℝ)+8*(m:ℝ)*polyWeight n P Q d K)) :
    Witness A (2*R) := by
  classical
  obtain ⟨C0,hC0C,hC0m⟩ := exists_subset_card_eq hsize
  let Ppool := range (2*P)
  let Qpool := range (2*Q)
  let v := polyWeight n P Q d K
  let T := 2*(2*D*(2*Q)+R+(4*l+2))
  have hC0A : C0⊆A := hC0C.trans hCA
  have hband0 : ∀ a∈C0,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
      Q≤secondPrime a ∧ secondPrime a<2*Q ∧ (twoSupport y a).card=d := fun a ha=>hband a (hC0C ha)
  have hw : ∀ p∈roughPool n y,0≤K/(p:ℝ) ∧ K/(p:ℝ)≤1 := by
    intro p hp
    have H := (mem_filter.mp hp).2
    have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    exact ⟨div_nonneg (by linarith) hp0.le,(div_le_one hp0).mpr (hKy.trans (by exact_mod_cast H.le))⟩
  have hf : ∀ a∈C0,twoSupport y a⊆roughPool n y ∧ 4*(twoSupport y a).card≤y/2 ∧
      v≤∏ p∈twoSupport y a,K/(p:ℝ) := by
    intro a ha
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hband0 a ha
    exact ⟨twoSupport_subset (hA (hC0A ha)),by omega,
      poly_weight_lower (hA (hC0A ha)) hy hK hP hQ h1 h2 h4 h5 h6⟩
  have hv : 0≤v := by unfold v polyWeight; positivity
  have hv1 : v≤1 := by
    have hm0 : 0<m := by omega
    obtain ⟨a,ha⟩ := card_pos.mp (hC0m ▸ hm0)
    refine (hf a ha).2.2.trans ?_
    exact prod_le_one₀ (fun p hp=>(hw p ((hf a ha).1 hp)).1) (fun p hp=>(hw p ((hf a ha).1 hp)).2)
  have hmP : Ppool.card<C0.card := by simp [Ppool,hC0m]; omega
  have hlab : ∀ a∈C0,a.maxPrimeFac∈Ppool := fun a ha=>mem_range.mpr (hband0 a ha).2.2.1
  have hmargin' : (T:ℝ)<(((C0.card-Ppool.card:ℕ):ℝ)*v)^2/(8*((Ppool.card:ℝ)+(C0.card:ℝ)*v)) := by
    have E : 8*((Ppool.card:ℝ)+(C0.card:ℝ)*v)=8*((2*P:ℕ):ℝ)+8*(m:ℝ)*polyWeight n P Q d K := by simp only [Ppool,card_range,hC0m,v]; ring
    rw [E]
    simpa only [Ppool,card_range,hC0m,v,T] using hmargin
  obtain ⟨U,hU,hUc,hlarge⟩ := capped_surplus_aggregate (roughPool n y) C0 Ppool
    (fun p=>K/(p:ℝ)) Nat.maxPrimeFac (twoSupport y) hv hv1 hmP (show 0<y/2 by omega) hw hlab hf hsmall hmargin'
  let C1 := successSet C0 (twoSupport y) U
  let W := y.primesLE∪U
  have hC1C0 : C1⊆C0 := filter_subset _ _
  have hC1A : C1⊆A := hC1C0.trans hC0A
  have hW : W.card≤2*y-1 := by
    have H := (card_union_le y.primesLE U).trans (Nat.add_le_add (primesLE_card_le y) hUc)
    change W.card≤_ at H; omega
  have hQlab : ∀ a∈C1,secondPrime a∈Qpool := fun a ha=>mem_range.mpr (hband0 a (hC1C0 ha)).2.2.2.2.1
  have hpaths' : 2*Qpool.card<(D/2)^l := by simpa [Qpool,←mul_assoc] using hpaths
  have hE : 2*(2*D*Qpool.card+R+(4*l+2))+(C1.image Nat.maxPrimeFac).card<C1.card := by
    change T<(C1.card-(C1.image Nat.maxPrimeFac).card) at hlarge
    simp only [Qpool,card_range]
    change T+_<_
    omega
  have hextract := paired_multigraph_extract C1 Nat.maxPrimeFac secondPrime W (C1.image Nat.maxPrimeFac) Qpool
    (fun a ha=>mem_image_of_mem _ ha) hQlab hpaths' hE hpay hyM hW
  apply witness_of_paired_support hA hC1A hrn ?_ hextract
  intro a ha p hp
  have hs := support_insert_two ((mem_filter.mp ha).2) hp
  simpa only [mem_insert,mem_union,mem_singleton] using (show p∈W∪{a.maxPrimeFac,secondPrime a} from by
    simp only [mem_union,mem_insert,mem_singleton,W] at hs ⊢; tauto)

#print axioms poly_weight_lower
#print axioms poly_low_witness
end Erdos983Intermediate.Growth
