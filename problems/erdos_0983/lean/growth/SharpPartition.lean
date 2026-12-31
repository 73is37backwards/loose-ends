module
public import problems.erdos_0983.lean.growth.SecondPrime
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Pigeonhole lemma for a sufficiently large class of bounded labels. -/
theorem band_cell {α β : Type*} [DecidableEq α] [DecidableEq β]
    (C : Finset α) (I : Finset β) (g : α→β) (m:ℕ) (hm:0<m)
    (hI:0<I.card) (hg:∀ a∈C,g a∈I) (hsize:m*I.card≤C.card) :
    ∃ i∈I,m≤(C.filter (fun a=>g a=i)).card := by
  by_contra! hno
  have H := card_le_mul_card_image_of_maps_to hg (m-1) (fun i hi=>by have := hno i hi; omega)
  have J : (m-1)*I.card<m*I.card := Nat.mul_lt_mul_of_pos_right (by omega) hI
  omega

/-- The branch with exactly one rough prime needs no probability argument. -/
theorem one_rough_witness {A C : Finset ℕ} {n y r T m : ℕ}
    (hA:A⊆Icc 1 n) (hC:C⊆A)
    (hlabel:∀ a∈C,a.maxPrimeFac≤T) (hsecond:∀ a∈C,secondPrime a≤y)
    (hm: m≤C.card) (hlabels:2*(T+1)≤m)
    (hmargin:2*(T+1)*r^2<m^2) (hbudget:y+(r/2+1)≤r) (hrn:r≤n.primeCounting) : Witness A r := by
  classical
  let Q := range (T+1)
  have H := samePairs_lower C Nat.maxPrimeFac Q (fun a ha=>mem_range.mpr (by have := hlabel a ha; omega)) (by simp [Q]; omega)
  have J := (Nat.pow_le_pow_left hm 2).trans H
  have K : r*r<(samePairs C Nat.maxPrimeFac).card := by
    by_contra! hn
    have H' := Nat.mul_le_mul_left (2*(T+1)) hn
    simp only [Q,card_range] at J
    rw [←pow_two] at H'
    omega
  apply witness_of_pair_count (W:=y.primesLE) Nat.maxPrimeFac hA hC ?_ ?_ hrn K
  · intro a ha
    have H := lowSupport_empty_of_secondPrime (hsecond a ha)
    simpa using support_insert_low (U:=∅) (by rw [H] : lowSupport y a⊆∅)
  · exact (Nat.add_le_add_right (primesLE_card_le y) _).trans hbudget

/-- All but the two-rough-prime branch of the sharp upper gate.  The last
argument exposes that branch's precise interface for the graph gadget proof. -/
theorem sharp_partition_gate {n k t y u B T m r : ℕ} {K : ℝ}
    (hy:2≤y) (hB:0<B) (hBn:B≤n) (_hT:0<T) (hTB:T≤B) (hm:0<m)
    (hbad:((Icc 1 n).filter (fun a=>u<a.primeFactors.card)).card≤t/4)
    (hsize:n.primeCounting+t≤k)
    (hhigh:(r/2+1)*(n/B)^2≤t/4)
    (hbandCount:m*(Nat.log 2 n+1)^2≤t/16)
    (hlabel:4*B≤m) (hucap:4*u≤y/2)
    (hbudget:r/2+1+2*u≤r) (hcover:y+y/2+(r/2+1)≤r)
    (hsmooth:r<t/4) (hrn:r≤n.primeCounting)
    (hK:1≤K) (hKy:K≤y)
    (hsmall:∑ p∈roughPool n y, K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hone:2*(T+1)*r^2<m^2)
    (hmedium:∀ P:ℕ,0<P→P≤B→T<2*P→y<2*P→
      8*(P:ℝ)*(r:ℝ)^2<(m:ℝ)^2*pairWeight n P K)
    (htwo:∀ A C:Finset ℕ,A⊆Icc 1 n→C⊆A→t/16≤C.card→
      (∀ a∈C,y<secondPrime a ∧ a.maxPrimeFac≤T ∧ a.primeFactors.card≤u)→Witness A r) :
    Universal k n r := by
  classical
  intro A hA hAcard
  let G := A.filter (fun a=>a.primeFactors.card≤u)
  have hGA : G⊆A := filter_subset _ _
  have hGω : ∀ a∈G,a.primeFactors.card≤u := fun a ha=>(mem_filter.mp ha).2
  have hAbad : (A.filter (fun a=>¬a.primeFactors.card≤u)).card≤t/4 :=
    (card_le_card (fun a ha=>mem_filter.mpr ⟨hA (mem_filter.mp ha).1,lt_of_not_ge (mem_filter.mp ha).2⟩)).trans hbad
  have hGcount : G.card+(A.filter (fun a=>¬a.primeFactors.card≤u)).card=k := by
    rw [←hAcard]; exact card_filter_add_card_filter_not (s:=A) _
  let Hi := G.filter (fun a=>B<a.maxPrimeFac)
  let Lo := G.filter (fun a=>¬B<a.maxPrimeFac)
  have hHiG : Hi⊆G := filter_subset _ _
  have hLoG : Lo⊆G := filter_subset _ _
  have hdec : Hi.card+Lo.card=G.card := card_filter_add_card_filter_not (s:=G) _
  have hHi : ∀ a∈Hi,B<a.maxPrimeFac := fun a ha=>(mem_filter.mp ha).2
  have hHiLabels := high_labels_bound (C:=Hi) (hHiG.trans (hGA.trans hA)) hB hHi
  by_cases hHiSize : (Hi.image Nat.maxPrimeFac).card+(r/2+1)*(n/B)^2≤Hi.card
  · exact high_witness hB hBn hA (hHiG.trans hGA) (fun a ha=>⟨hHi a ha,hGω a (hHiG ha)⟩)
      (by omega : 0<r/2+1) (by omega : r<2*(r/2+1)) hbudget hrn hHiSize
  have hLoSize : t/2≤Lo.card := by omega
  let Sm := Lo.filter (fun a=>a.maxPrimeFac≤y)
  let Ro := Lo.filter (fun a=>¬a.maxPrimeFac≤y)
  have hSmLo : Sm⊆Lo := filter_subset _ _
  have hRoLo : Ro⊆Lo := filter_subset _ _
  have hRoA : Ro⊆A := hRoLo.trans (hLoG.trans hGA)
  have hdec' : Sm.card+Ro.card=Lo.card := card_filter_add_card_filter_not (s:=Lo) _
  by_cases hSm : r<Sm.card
  · apply witness_of_small_cover hA (hSmLo.trans (hLoG.trans hGA)) hSm
      ((primesLE_card_le y).trans (by omega)) hrn
    intro a ha
    exact smooth_support ((mem_Icc.mp (hA (hGA (hLoG (hSmLo ha))))).1) (mem_filter.mp ha).2
  have hRoSize : t/4≤Ro.card := by omega
  let Me := Ro.filter (fun a=>T<a.maxPrimeFac)
  let Sl := Ro.filter (fun a=>¬T<a.maxPrimeFac)
  have hMeRo : Me⊆Ro := filter_subset _ _
  have hSlRo : Sl⊆Ro := filter_subset _ _
  have hMeA : Me⊆A := hMeRo.trans hRoA
  have hSlA : Sl⊆A := hSlRo.trans hRoA
  have hmedec : Me.card+Sl.card=Ro.card := card_filter_add_card_filter_not (s:=Ro) _
  let I := range (Nat.log 2 n+1)
  have hI : 0<I.card := by simp [I]
  have hI1 : 1≤I.card := by omega
  have hI2 : I.card≤I.card^2 := by rw [pow_two]; simpa using Nat.mul_le_mul_right I.card hI1
  have hmi : m*I.card≤t/16 := (Nat.mul_le_mul_left m hI2).trans (by simpa [I] using hbandCount)
  have hmt : m≤t/16 := (show m≤m*I.card by simpa using Nat.mul_le_mul_left m hI1).trans hmi
  by_cases hMeSize : t/8≤Me.card
  · let idx := fun a:ℕ=>Nat.log 2 a.maxPrimeFac
    have hmap : ∀ a∈Me,idx a∈I := by
      intro a ha
      apply mem_range.mpr
      dsimp [idx]
      have H := Nat.log_mono_right (b:=2) (Nat.maxPrimeFac_le.trans (mem_Icc.mp (hA (hMeA ha))).2)
      omega
    obtain ⟨i,hi,hic⟩ := band_cell Me I idx m hm hI hmap (by omega)
    let C := Me.filter (fun a=>idx a=i)
    let P := 2^i
    have hCMe : C⊆Me := filter_subset _ _
    have hCA : C⊆A := hCMe.trans hMeA
    have hCband : ∀ a∈C,y<a.maxPrimeFac ∧ P≤a.maxPrimeFac ∧ a.maxPrimeFac<2*P ∧ a.primeFactors.card≤u := by
      intro a ha
      have hrough : y<a.maxPrimeFac := lt_of_not_ge (mem_filter.mp (hMeRo (hCMe ha))).2
      have hidx : Nat.log 2 a.maxPrimeFac=i := (mem_filter.mp ha).2
      refine ⟨hrough,?_,?_,hGω a (hLoG (hRoLo (hMeRo (hCMe ha))))⟩
      · change 2^i≤a.maxPrimeFac
        rw [←hidx]; exact Nat.pow_log_le_self _ (by omega)
      · change a.maxPrimeFac<2*2^i
        rw [←hidx]; simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) a.maxPrimeFac
    have hCcap : ∀ a∈C,a.maxPrimeFac≤B := fun a ha=>le_of_not_gt (mem_filter.mp (hRoLo (hMeRo (hCMe ha)))).2
    have hP : 0<P := by positivity
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<C.card from hm.trans_le hic)
    have hPB := (hCband a ha).2.1.trans (hCcap a ha)
    have hyP := (hCband a ha).1.trans (hCband a ha).2.2.1
    have hTP := (mem_filter.mp (hCMe ha)).2.trans (hCband a ha).2.2.1
    apply low_band_witness (C:=C) (u:=u) (cap:=y/2) (P:=P) (m:=m)
      hA hCA hCband hP (by omega) hic (by omega) hucap hcover hrn
      (fun p=>K/(p:ℝ)) (pairWeight n P K) ?_ hsmall (Real.exp_nonneg _) ?_ (hmedium P hP hPB hTP hyP)
    · intro p hp
      have hp' : y<p := (mem_filter.mp hp).2
      have hpR : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
      exact ⟨div_nonneg (by linarith) hpR.le,(div_le_one hpR).mpr (hKy.trans (by exact_mod_cast hp'.le))⟩
    · intro a ha b hb he
      exact rough_weight_lower hy hK hKy hP (hA (hCA ha)) (hA (hCA hb)) he
        (hCband a ha).1 (hCband a ha).2.1 (hCband a ha).2.2.1
  have hSlSize : t/8≤Sl.card := by omega
  let One := Sl.filter (fun a=>secondPrime a≤y)
  let Two := Sl.filter (fun a=>¬secondPrime a≤y)
  have hOneSl : One⊆Sl := filter_subset _ _
  have hTwoSl : Two⊆Sl := filter_subset _ _
  have hOneA : One⊆A := hOneSl.trans hSlA
  have hTwoA : Two⊆A := hTwoSl.trans hSlA
  have hdec'' : One.card+Two.card=Sl.card := card_filter_add_card_filter_not (s:=Sl) _
  by_cases hOneSize : t/16≤One.card
  · apply one_rough_witness hA hOneA
      (fun a ha=>le_of_not_gt (mem_filter.mp (hOneSl ha)).2)
      (fun a ha=>(mem_filter.mp ha).2)
      (hmt.trans hOneSize) (by omega) hone (by omega) hrn
  have hTwoSize : t/16≤Two.card := by omega
  apply htwo A Two hA hTwoA hTwoSize
  intro a ha
  exact ⟨lt_of_not_ge (mem_filter.mp ha).2,le_of_not_gt (mem_filter.mp (hTwoSl ha)).2,
    hGω a (hLoG (hRoLo (hSlRo (hTwoSl ha))))⟩

#print axioms one_rough_witness
#print axioms sharp_partition_gate
end Erdos983Intermediate.Growth
