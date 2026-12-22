module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section
open scoped BigOperators
namespace PrimeLift

section
variable {ι G R : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] [CommRing R]

/-- The coefficient of X^x in the signed subset sum of the indexed family S. -/
noncomputable def signedCoeff (a : ι → G) (S : Finset ι) (x : G) : R :=
  ∑ I ∈ S.powerset, if (∑ i ∈ I, a i) = x then (-1 : R)^I.card else 0

theorem signedCoeff_insert (a : ι → G) (S : Finset ι) (j : ι)
    (hj : j ∉ S) (x : G) :
    signedCoeff (R:=R) a (insert j S) x =
      signedCoeff (R:=R) a S x - signedCoeff (R:=R) a S (x-a j) := by
  classical
  have hd : Disjoint S.powerset (S.powerset.image (insert j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro I hI hJ
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hJ
    exact hj (Finset.mem_powerset.mp hI (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert j : Finset ι → Finset ι) S.powerset := by
    intro I hI K hK he
    have hI' : j ∉ I := fun h => hj (Finset.mem_powerset.mp hI h)
    have hK' : j ∉ K := fun h => hj (Finset.mem_powerset.mp hK h)
    simpa [Finset.erase_insert hI', Finset.erase_insert hK'] using congrArg (fun s : Finset ι => s.erase j) he
  unfold signedCoeff
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj]
  have hterm : ∀ I ∈ S.powerset,
      (if (∑ i ∈ insert j I, a i) = x then (-1:R)^(insert j I).card else 0) =
      -(if (∑ i ∈ I, a i) = x-a j then (-1:R)^I.card else 0) := by
    intro I hI
    have hn : j ∉ I := fun h => hj (Finset.mem_powerset.mp hI h)
    rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, pow_succ]
    have he : a j + (∑ i ∈ I, a i) = x ↔ (∑ i ∈ I, a i) = x-a j := by
      rw [add_comm, eq_sub_iff_add_eq]
    by_cases h : (∑ i ∈ I, a i) = x-a j
    · have h' := he.mpr h
      rw [ite_eq_left h', ite_eq_left h]
      ring
    · have h' : ¬ a j + (∑ i ∈ I,a i) = x := fun hh => h (he.mp hh)
      rw [ite_eq_right h',ite_eq_right h,neg_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg]

omit [DecidableEq ι] in
theorem signedCoeff_support (a : ι → G) (S : Finset ι) (x : G)
    (h : signedCoeff (R:=R) a S x ≠ 0) :
    ∃ I ⊆ S, ∑ i ∈ I, a i = x := by
  classical
  by_contra hn
  apply h
  unfold signedCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hi : (∑ i ∈ I,a i) ≠ x := fun he => hn ⟨I,Finset.mem_powerset.mp hI,he⟩
  simp [hi]

/-- An inclusion-free argument using a maximal nonzero coefficient at zero.
It relies only on the signed coefficient insertion recursion, not a basis theorem. -/
theorem maximal_adjust (a : ι → G) (B C : Finset ι)
    (hBC : Disjoint B C) (h0 : signedCoeff (R:=R) a B 0 ≠ 0)
    (hmax : ∀ T ⊆ C, T.Nonempty → signedCoeff (R:=R) a (B∪T) 0 = 0) :
    ∀ T ⊆ C, ∃ I ⊆ B, ∑ i ∈ I,a i = -(∑ i ∈ T,a i) := by
  classical
  have htranslate : ∀ U ⊆ C, ∀ T ⊆ C, Disjoint T U →
      signedCoeff (R:=R) a (B∪T) (-(∑ i ∈ U,a i)) =
      signedCoeff (R:=R) a (B∪T) 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro hU T hT hd; simp
    | @insert j U hj ih =>
      intro hU T hT hd
      have hjC : j ∈ C := hU (Finset.mem_insert_self _ _)
      have hUC : U ⊆ C := (Finset.subset_insert _ _).trans hU
      have hjB : j ∉ B := fun h => (Finset.disjoint_left.mp hBC) h hjC
      have hjT : j ∉ T := fun h => (Finset.disjoint_left.mp hd) h (Finset.mem_insert_self _ _)
      have hn : j ∉ B∪T := by simp [hjB,hjT]
      have hTU : Disjoint T U := hd.mono_right (Finset.subset_insert _ _)
      have hTI : insert j T ⊆ C := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact hjC
        · exact hT hk
      have hdi : Disjoint (insert j T) U := by
        refine Finset.disjoint_left.mpr ?_
        intro k hk hu
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact hj hu
        · exact (Finset.disjoint_left.mp hTU) hk hu
      have he := ih hUC T hT hTU
      have he' := ih hUC (insert j T) hTI hdi
      have hzero := hmax (insert j T) hTI ⟨j,Finset.mem_insert_self _ _⟩
      have hunion : B ∪ insert j T = insert j (B∪T) := by
        ext k; simp
      rw [hzero,hunion,signedCoeff_insert a (B∪T) j hn] at he'
      rw [← he] 
      rw [Finset.sum_insert hj]
      have hx : -(a j + ∑ i ∈ U,a i) = -(∑ i ∈ U,a i) - a j := by abel
      rw [hx]
      exact (sub_eq_zero.mp he').symm
  intro T hT
  have h := htranslate T hT ∅ (Finset.empty_subset C) (by simp : Disjoint ∅ T)
  simp only [Finset.union_empty] at h
  apply signedCoeff_support (R:=R) a B _
  rw [h]
  exact h0

end
end PrimeLift
