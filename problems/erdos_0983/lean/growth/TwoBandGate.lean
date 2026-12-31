module
public import problems.erdos_0983.lean.growth.TwoWeight
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

/-- Pigeonhole both largest distinct prime factors into dyadic bands,
retaining a class of m or more integers. -/
theorem two_band_class {C : Finset ℕ} {n y T u m : ℕ}
    (hC : C⊆Icc 1 n) (hy : 2≤y) (hm : 0<m)
    (hc : ∀ a∈C,y<secondPrime a ∧ a.maxPrimeFac≤T ∧ a.primeFactors.card≤u)
    (hsize : m*(Nat.log 2 n+1)^2≤C.card) :
    ∃ (P Q : ℕ) (D : Finset ℕ), 0<P ∧ 0<Q ∧ Q≤P ∧ P≤T ∧ y<2*Q ∧ D⊆C ∧ m≤D.card ∧
      (∀ a∈D,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
        Q≤secondPrime a ∧ secondPrime a<2*Q ∧ a.primeFactors.card≤u) := by
  classical
  let idx := fun a : ℕ => (Nat.log 2 a.maxPrimeFac,Nat.log 2 (secondPrime a))
  let I := range (Nat.log 2 n+1)
  let J := I×ˢ I
  have hmap : ∀ a∈C, idx a∈J := by
    intro a ha
    have hp : a.maxPrimeFac≤n := Nat.maxPrimeFac_le.trans (mem_Icc.mp (hC ha)).2
    have hq : secondPrime a≤n := (secondPrime_le_max (mem_Icc.mp (hC ha)).1).trans hp
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hp)
    · exact Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hq)
  have hJc : J.card=(Nat.log 2 n+1)^2 := by simp [J,I,pow_two]
  have hJpos : 0<J.card := by rw [hJc]; positivity
  have hcell : ∃ ij∈J,m≤(C.filter (fun a=>idx a=ij)).card := by
    by_contra! hno
    have H := card_le_mul_card_image_of_maps_to hmap (m-1) (fun ij hij=>by have := hno ij hij; omega)
    have H' := Nat.mul_lt_mul_of_pos_right (show m-1<m by omega) hJpos
    have H'' : m*J.card≤C.card := by rw [hJc]; exact hsize
    omega
  obtain ⟨ij,hij,hic⟩ := hcell
  let D := C.filter (fun a=>idx a=ij)
  let P := 2^ij.1
  let Q := 2^ij.2
  have hDC : D⊆C := filter_subset _ _
  have hDsize : m≤D.card := hic
  have hDband : ∀ a∈D,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
      Q≤secondPrime a ∧ secondPrime a<2*Q ∧ a.primeFactors.card≤u := by
    intro a ha
    have hp := hc a (hDC ha)
    have hi := (mem_filter.mp ha).2
    have h1 : Nat.log 2 a.maxPrimeFac=ij.1 := by
      exact congrArg (fun z:ℕ×ℕ=>z.1) hi
    have h2 : Nat.log 2 (secondPrime a)=ij.2 := by
      change (idx a).2=ij.2
      rw [hi]
    have hqpos : 0<secondPrime a := by omega
    have hppos : 0<a.maxPrimeFac := hqpos.trans_le (secondPrime_le_max (mem_Icc.mp (hC (hDC ha))).1)
    refine ⟨hp.1,?_ ,?_ ,?_ ,?_ ,hp.2.2⟩
    · dsimp [P]; rw [←h1]; exact Nat.pow_log_le_self _ hppos.ne'
    · dsimp [P]; rw [←h1]; simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) a.maxPrimeFac
    · dsimp [Q]; rw [←h2]; exact Nat.pow_log_le_self _ hqpos.ne'
    · dsimp [Q]; rw [←h2]; simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) (secondPrime a)
  obtain ⟨a,ha⟩ := card_pos.mp (hm.trans_le hDsize)
  have hband := hDband a ha
  have hle : Q≤P := by
    have h1 := congrArg Prod.fst (mem_filter.mp ha).2
    have h2 := congrArg Prod.snd (mem_filter.mp ha).2
    dsimp [idx] at h1 h2
    have H := Nat.log_mono_right (b:=2) (secondPrime_le_max (mem_Icc.mp (hC (hDC ha))).1)
    rw [h1,h2] at H
    exact Nat.pow_le_pow_right (by decide) H
  exact ⟨P,Q,D,by positivity,by positivity,hle,hband.2.1.trans (hc a (hDC ha)).2.1,
    hband.1.trans hband.2.2.2.2.1,hDC,hDsize,hDband⟩

/-- The finite bridge uses the graph theorem solely through this labelled
multigraph conclusion; all graph labels are the original integer members. -/
def TwoGraphConclusion (d l y r : ℕ) : Prop :=
  ∀ (C:Finset ℕ) (V:Finset (Sum ℕ ℕ)),
    (∀ a∈C,Sum.inl a.maxPrimeFac∈V ∧ Sum.inr (secondPrime a)∈V) →
    V.card<(d/2)^l → 2*d*V.card+r+(4*l+2)<C.card →
    ∃ B⊆C,r<B.card ∧ (B.image Nat.maxPrimeFac).card+(B.image secondPrime).card≤r-2*y

/-- Weighted finite sampling of cofactor supports, followed by the labelled
multigraph extraction, yields exactly r-prime witnesses. -/
theorem two_band_witness {A C : Finset ℕ} {n y u r P Q m D d l : ℕ} {K : ℝ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A)
    (hband:∀ a∈C,y<secondPrime a ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧
      Q≤secondPrime a ∧ secondPrime a<2*Q ∧ a.primeFactors.card≤u)
    (hy:2≤y) (hP:0<P) (hQ:0<Q) (hm:m≤C.card)
    (hK:1≤K) (hKy:K≤y) (hucap:2*u≤y/2)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hpaths:2*P+2*Q<(d/2)^l) (hD:2*d*(2*P+2*Q)+r+(4*l+2)≤D*(2*P+2*Q))
    (hbudget:2*y≤r) (hrn:r≤n.primeCounting)
    (hmargin:2*(D:ℝ)*(2*(P:ℝ)+2*(Q:ℝ))<(m:ℝ)*singleWeight n P Q K)
    (hgraph:TwoGraphConclusion d l y r) : Witness A r := by
  classical
  let N := 2*P+2*Q
  let T := D*N
  let w := fun p : ℕ=>K/(p:ℝ)
  have hcap : 0<y/2 := by omega
  have hF : ∀ a∈C,twoSupport y a⊆roughPool n y ∧ ((twoSupport y a).card:ℝ)≤((y/2:ℕ):ℝ)/2 := by
    intro a ha
    refine ⟨twoSupport_subset (hA (hCA ha)),?_⟩
    have H := twoSupport_card (y:=y) (hband a ha).2.2.2.2.2
    have J : 2*(twoSupport y a).card≤y/2 := by omega
    have J' : (2:ℝ)*(twoSupport y a).card≤((y/2:ℕ):ℝ) := by exact_mod_cast J
    linarith
  have hw : ∀ p∈roughPool n y,0≤w p ∧ w p≤1 := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by exact_mod_cast (show 0<p by omega))).mpr (hKy.trans (by exact_mod_cast hp'.le))⟩
  have hv : 0≤singleWeight n P Q K := (Real.exp_pos _).le
  have hsum : (m:ℝ)*singleWeight n P Q K≤∑ a∈C,∏ p∈twoSupport y a,w p := by
    calc
      _≤(C.card:ℝ)*singleWeight n P Q K := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hv
      _=∑ a∈C,singleWeight n P Q K := by simp [nsmul_eq_mul]
      _≤_ := sum_le_sum (fun a ha=>two_weight_lower (hA (hCA ha)) hy hK hKy hP hQ
        (hband a ha).1 (hband a ha).2.1 (hband a ha).2.2.2.1 (hband a ha).2.2.2.2.1)
  have hlarge : (T:ℝ)<(1/2:ℝ)*∑ a∈C,∏ p∈twoSupport y a,w p := by
    dsimp [T,N]
    push_cast
    nlinarith only [hmargin,hsum]
  obtain ⟨U,hU,hUc,hCt⟩ := exists_capped_sample (roughPool n y) C (twoSupport y) w (y/2) T hcap hF hw hsmall hlarge
  let C' := C.filter (fun a=>twoSupport y a⊆U)
  have hC'C : C'⊆C := filter_subset _ _
  let V : Finset (Sum ℕ ℕ) := ((range (2*P)).image Sum.inl)∪((range (2*Q)).image Sum.inr)
  have hV : V.card≤N := by
    have H := card_union_le ((range (2*P)).image (Sum.inl : ℕ→Sum ℕ ℕ)) ((range (2*Q)).image Sum.inr)
    have H1 := card_image_le (s:=range (2*P)) (f:=(Sum.inl : ℕ→Sum ℕ ℕ))
    have H2 := card_image_le (s:=range (2*Q)) (f:=(Sum.inr : ℕ→Sum ℕ ℕ))
    simp only [card_range] at H1 H2
    change V.card≤_ at H
    omega
  have hend : ∀ a∈C',Sum.inl a.maxPrimeFac∈V ∧ Sum.inr (secondPrime a)∈V := by
    intro a ha
    exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (hband a (hC'C ha)).2.2.1)),
      mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (hband a (hC'C ha)).2.2.2.2.1))⟩
  have hVpaths : V.card<(d/2)^l := hV.trans_lt hpaths
  have hVE : 2*d*V.card+r+(4*l+2)<C'.card := by
    have H := Nat.mul_le_mul_left (2*d) hV
    change T<C'.card at hCt
    dsimp [N,T] at H hCt
    omega
  obtain ⟨B,hB,hBc,hBlabels⟩ := hgraph C' V hend hVpaths hVE
  let W := y.primesLE∪U
  let F := W∪(B.image Nat.maxPrimeFac∪B.image secondPrime)
  have hW : W.card≤2*y := by
    have H := card_union_le y.primesLE U
    have H' := primesLE_card_le y
    change W.card≤_ at H
    omega
  have hFbudget : F.card≤r := by
    have H := card_union_le W (B.image Nat.maxPrimeFac∪B.image secondPrime)
    have H' := card_union_le (B.image Nat.maxPrimeFac) (B.image secondPrime)
    change F.card≤_ at H
    omega
  apply witness_of_small_cover (E:=F) hA (hB.trans (hC'C.trans hCA)) hBc hFbudget hrn
  intro a ha p hp
  have H := support_insert_two (mem_filter.mp (hB ha)).2 hp
  rcases mem_insert.mp H with H|H
  · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨a,ha,H.symm⟩))
  rcases mem_insert.mp H with H|H
  · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨a,ha,H.symm⟩))
  · exact mem_union_left _ H

/-- Whole two-largest-prime class, with the two dyadic-band gates uniform. -/
theorem two_class_witness {A C : Finset ℕ} {n y T u r m D d l : ℕ} {K : ℝ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A)
    (hc:∀ a∈C,y<secondPrime a ∧ a.maxPrimeFac≤T ∧ a.primeFactors.card≤u)
    (hy:2≤y) (hm:0<m) (hsize:m*(Nat.log 2 n+1)^2≤C.card)
    (hK:1≤K) (hKy:K≤y) (hucap:2*u≤y/2)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hpaths:4*T<(d/2)^l) (hD:2*d+r+(4*l+2)≤D)
    (hbudget:2*y≤r) (hrn:r≤n.primeCounting)
    (hmargin:∀ P Q:ℕ,0<P→0<Q→Q≤P→P≤T→y<2*Q→
      2*(D:ℝ)*(2*(P:ℝ)+2*(Q:ℝ))<(m:ℝ)*singleWeight n P Q K)
    (hgraph:TwoGraphConclusion d l y r) : Witness A r := by
  obtain ⟨P,Q,C',hP,hQ,hQP,hPT,hyQ,hCC',hmC',hband⟩ := two_band_class (hCA.trans hA) hy hm hc hsize
  have hN : 1≤2*P+2*Q := by omega
  have hpath' : 2*P+2*Q<(d/2)^l := (show 2*P+2*Q≤4*T by omega).trans_lt hpaths
  have hD' : 2*d*(2*P+2*Q)+r+(4*l+2)≤D*(2*P+2*Q) := by
    calc
      _≤(2*d+r+(4*l+2))*(2*P+2*Q) := by
        have H := Nat.mul_le_mul_left (r+(4*l+2)) hN
        nlinarith only [H]
      _≤_ := Nat.mul_le_mul_right _ hD
  exact two_band_witness hA (hCC'.trans hCA) hband hy hP hQ hmC' hK hKy hucap hsmall
    hpath' hD' hbudget hrn (hmargin P Q hP hQ hQP hPT hyQ) hgraph

#print axioms two_band_class
#print axioms two_band_witness
#print axioms two_class_witness
end Erdos983Intermediate.Growth
