module
public import problems.erdos_0983.lean.growth.UpperGate
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Filter Real
open scoped Topology BigOperators

theorem sqrt_prime_support {n a:ℕ} (ha:a∈Icc 1 n) :
    a.primeFactors⊆insert a.maxPrimeFac n.sqrt.primesLE := by
  intro p hp
  by_cases he:p=a.maxPrimeFac
  · exact mem_insert.mpr (Or.inl he)
  · apply mem_insert.mpr
    right
    have ha0 := (mem_Icc.mp ha).1
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpp : p≤a.maxPrimeFac := Nat.le_maxPrimeFac (by omega) hpP (Nat.dvd_of_mem_primeFactors hp)
    have hqP : a.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (hpP.one_lt.trans_le (hpp.trans Nat.maxPrimeFac_le))
    have hcop := (Nat.coprime_primes hpP hqP).mpr he
    have hdvd := hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) Nat.maxPrimeFac_dvd
    have H := Nat.le_of_dvd ha0 hdvd
    refine Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr ?_,hpP⟩
    exact (Nat.mul_le_mul_left p hpp).trans (H.trans (mem_Icc.mp ha).2)

theorem card_selected_fibers (C U:Finset ℕ) (g:ℕ→ℕ) :
    (C.filter (fun a=>g a∈U)).card=∑ p∈U,(fiber C g p).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s:=C.filter (fun a=>g a∈U)) (t:=U) (f:=g)
    (fun a ha=>(mem_filter.mp ha).2)]
  apply sum_congr rfl
  intro p hp
  congr 1
  ext a
  simp only [fiber,mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hp⟩,h.2⟩⟩

/-- Erdős's universal upper bound, with exact prime-support padding. -/
theorem sqrt_universal_bound {n k:ℕ} (hk:n.primeCounting<k) :
    f k n≤2*n.sqrt.primeCounting+1 := by
  classical
  let S:=n.sqrt.primesLE
  let m:=S.card
  let r:=2*m+1
  have hr : r=2*n.sqrt.primeCounting+1 := by simp [r,m,S,Nat.primesLE_card_eq_primeCounting]
  rw [←hr]
  by_cases hrn:r≤n.primeCounting
  · apply f_le
    intro A hA hAc
    let C:=A.filter (fun a=>n.sqrt<a.maxPrimeFac)
    let L:=A.filter (fun a=>¬n.sqrt<a.maxPrimeFac)
    let D:=C.image Nat.maxPrimeFac
    let rep:=D.filter (fun p=>2≤(fiber C Nat.maxPrimeFac p).card)
    have hCA:C⊆A := filter_subset _ _
    have hLA:L⊆A := filter_subset _ _
    have hCL : Disjoint C L := disjoint_filter_filter_not A A (fun a=>n.sqrt<a.maxPrimeFac)
    have hS : S⊆n.primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.sqrt_le_self n),(Nat.mem_primesLE.mp hp).2⟩
    have hD : D⊆n.primesLE\S := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      have haI := hA (hCA ha)
      have hs := (mem_filter.mp ha).2
      have hn : 1≤n := (mem_Icc.mp haI).1.trans (mem_Icc.mp haI).2
      have hs1 : 1≤n.sqrt := Nat.le_sqrt.mpr (by simpa using hn)
      have hpP : a.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt
        ((lt_of_le_of_lt hs1 hs).trans_le Nat.maxPrimeFac_le)
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.maxPrimeFac_le.trans (mem_Icc.mp haI).2,hpP⟩,
        fun h=>(not_le_of_gt hs) (Nat.mem_primesLE.mp h).1⟩
    have hDcard : D.card+m≤n.primeCounting := by
      have H := card_le_card hD
      rw [card_sdiff_of_subset hS,Nat.primesLE_card_eq_primeCounting] at H
      have Hs := card_le_card hS
      rw [Nat.primesLE_card_eq_primeCounting] at Hs
      omega
    have hAC : L.card+C.card=k := by
      rw [add_comm,←hAc]
      exact card_filter_add_card_filter_not (s:=A) (p:=fun a=>n.sqrt<a.maxPrimeFac)
    have hLsup : ∀ a∈L,a.primeFactors⊆S := fun a ha=>smooth_support (mem_Icc.mp (hA (hLA ha))).1 (le_of_not_gt (mem_filter.mp ha).2)
    have hCsup : ∀ a∈C,a.primeFactors⊆insert a.maxPrimeFac S := fun a ha=>sqrt_prime_support (hA (hCA ha))
    by_cases hDlarge:m+1≤D.card
    · have hUexists : ∃ U⊆D,U.card=m+1 ∧ r<L.card+∑ p∈U,(fiber C Nat.maxPrimeFac p).card := by
        by_cases hrep:m+1≤rep.card
        · obtain ⟨U,hU,hUc⟩ := exists_subset_card_eq hrep
          refine ⟨U,hU.trans (filter_subset _ _),hUc,?_⟩
          have H : 2*U.card≤∑ p∈U,(fiber C Nat.maxPrimeFac p).card := by
            rw [←show ∑ _p∈U,(2:ℕ)=2*U.card by simp [mul_comm]]
            exact sum_le_sum (fun p hp=>(mem_filter.mp (hU hp)).2)
          omega
        · have hrD:rep⊆D := filter_subset _ _
          have hdiff : m+1-rep.card≤(D\rep).card := by rw [card_sdiff_of_subset hrD]; omega
          obtain ⟨V,hV,hVc⟩ := exists_subset_card_eq hdiff
          let U:=rep∪V
          have hd : Disjoint rep V := disjoint_left.mpr (fun p hp hv=>(mem_sdiff.mp (hV hv)).2 hp)
          have hUc:U.card=m+1 := by rw [show U=rep∪V from rfl,card_union_of_disjoint hd,hVc]; omega
          have hUD:U⊆D := union_subset hrD (hV.trans sdiff_subset)
          have hleft : ∑ p∈D\U,(fiber C Nat.maxPrimeFac p).card≤(D\U).card := by
            calc
              _ ≤ ∑ _p∈D\U,(1:ℕ) := by
                apply sum_le_sum
                intro p hp
                have hh := (mem_sdiff.mp hp)
                have hnrep : p∉rep := fun h=>hh.2 (mem_union_left _ h)
                have hn2 : ¬2≤(fiber C Nat.maxPrimeFac p).card := fun h=>hnrep (mem_filter.mpr ⟨hh.1,h⟩)
                omega
              _ = _ := by simp
          have hsum : (∑ p∈U,(fiber C Nat.maxPrimeFac p).card)+∑ p∈D\U,(fiber C Nat.maxPrimeFac p).card=C.card := by
            rw [add_comm,sum_sdiff hUD,←card_eq_sum_fiber]
          rw [card_sdiff_of_subset hUD,hUc] at hleft
          refine ⟨U,hUD,hUc,?_⟩
          omega
      obtain ⟨U,hUD,hUc,hcount⟩ := hUexists
      let C' := C.filter (fun a=>a.maxPrimeFac∈U)
      let A' := L∪C'
      have hA'A : A'⊆A := union_subset hLA ((filter_subset _ _).trans hCA)
      have hdis : Disjoint L C' := hCL.symm.mono_right (filter_subset _ _)
      have hA'c : r<A'.card := by
        rw [show A'=L∪C' from rfl,card_union_of_disjoint hdis,show C' = C.filter (fun a=>a.maxPrimeFac∈U) from rfl,
          card_selected_fibers]
        exact hcount
      have hsupp : ∀ a∈A',a.primeFactors⊆S∪U := by
        intro a ha
        rcases mem_union.mp ha with H|H
        · exact (hLsup _ H).trans subset_union_left
        · have H' := mem_filter.mp H
          exact (hCsup _ H'.1).trans (insert_subset_iff.mpr ⟨mem_union_right _ H'.2,subset_union_left⟩)
      apply witness_of_small_cover hA hA'A hA'c ?_ hrn hsupp
      exact (card_union_le S U).trans (by rw [hUc]; omega)
    · have hE : (S∪D).card≤r := (card_union_le S D).trans (by omega)
      have hAS : ∀ a∈A,a.primeFactors⊆S∪D := by
        intro a ha
        by_cases hq:n.sqrt<a.maxPrimeFac
        · have H : a.maxPrimeFac∈D := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hq⟩,rfl⟩
          exact (sqrt_prime_support (hA ha)).trans (insert_subset_iff.mpr ⟨mem_union_right _ H,subset_union_left⟩)
        · exact (smooth_support (mem_Icc.mp (hA ha)).1 (le_of_not_gt hq)).trans subset_union_left
      exact witness_of_small_cover hA subset_rfl (by omega) hE hrn hAS
  · exact (f_le (universal_at_prime_count hk)).trans (by omega)

theorem sqrt_upper_eventual {k:ℕ→ℕ} (hk:∀ᶠ n in atTop,n.primeCounting<k n)
    {b:ℝ} (hb:1/2<b) :
    ∀ᶠ n in atTop,log (f (k n) n:ℝ)/X n<b := by
  filter_upwards [hk,eventually_gt_atTop (0:ℕ),
    X_tendsto.eventually_gt_atTop (log 3/(b-1/2)+1)] with n hn hn0 hx
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn0
  have hb' : 0<b-1/2 := by linarith
  have hX : 0<X n := by linarith [div_nonneg (Real.log_nonneg (by norm_num: (1:ℝ)≤3)) hb'.le]
  have H := sqrt_universal_bound hn
  have H' := primesLE_card_le n.sqrt
  rw [Nat.primesLE_card_eq_primeCounting] at H'
  have hf : (f (k n) n:ℝ)≤2*(n.sqrt:ℝ)+1 := by exact_mod_cast (H.trans (by omega))
  have hs : (n.sqrt:ℝ)≤sqrt (n:ℝ) := by
    have Hs : ((n.sqrt:ℝ))^2≤n := by exact_mod_cast Nat.sqrt_le' n
    nlinarith [Real.sq_sqrt hnR.le,Real.sqrt_nonneg (n:ℝ)]
  have hs1 : 1≤sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn0)
  have h3 : (f (k n) n:ℝ)≤3*sqrt (n:ℝ) := by linarith
  by_cases hf0:f (k n) n=0
  · simp [hf0]; linarith
  · have hfpos : 0<(f (k n) n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
    have hlog := Real.log_le_log hfpos h3
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by positivity)] at hlog
    change log (f (k n) n:ℝ)≤log 3+X n/2 at hlog
    apply (div_lt_iff₀ hX).mpr
    have Hx := (div_lt_iff₀ hb').mp (show log 3/(b-1/2)<X n by linarith)
    nlinarith only [Hx,hlog]

#print axioms sqrt_universal_bound
end Erdos983Intermediate.Growth
