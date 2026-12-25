module

public import problems.erdos_0610.lean.Definitions

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V]

def candidates (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V)) (S : Finset V) : Finset V :=
  by classical exact R.filter (fun x => x ∉ S ∧ insert x S ∈ F ∧ ¬ SafeLocal G R (insert x S))

def profileClass (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V)) (S P : Finset V) : Finset V :=
  by classical exact (candidates G R F S).filter (fun x => neighbors G S x = P)

@[simp] theorem mem_candidates {G : SimpleGraph V} {R S : Finset V} {F : Finset (Finset V)} {x : V} :
    x ∈ candidates G R F S ↔ x ∈ R ∧ x ∉ S ∧ insert x S ∈ F ∧ ¬ SafeLocal G R (insert x S) := by
  classical simp [candidates]

@[simp] theorem mem_profileClass {G : SimpleGraph V} {R S P : Finset V} {F : Finset (Finset V)} {x : V} :
    x ∈ profileClass G R F S P ↔ x ∈ candidates G R F S ∧ neighbors G S x = P := by
  classical simp only [profileClass, mem_filter]

theorem profile_independent (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (S P : Finset V) (hS : SafeLocal G R S) :
    ∀ x ∈ profileClass G R F S P, ∀ y ∈ profileClass G R F S P, x ≠ y → ¬ G.Adj x y := by
  classical
  intro x hx y hy hne hxy
  obtain ⟨hx0, hxp⟩ := mem_profileClass.mp hx
  obtain ⟨hy0, hyp⟩ := mem_profileClass.mp hy
  obtain ⟨hxR, hxS, _hxf, hbad⟩ := mem_candidates.mp hx0
  obtain ⟨hyR, hyS, _hyf, _hbad⟩ := mem_candidates.mp hy0
  unfold SafeLocal at hbad
  push Not at hbad
  obtain ⟨K,hK,hsub⟩ := hbad
  have hxK : x ∈ K := by
    by_contra hxK
    apply hS K hK
    intro z hz
    exact (mem_insert.mp (hsub hz)).resolve_left (fun h => hxK (h ▸ hz))
  have hynK : y ∉ K := by
    intro h
    rcases mem_insert.mp (hsub h) with e | e
    · exact hne e.symm
    · exact hyS e
  have hyAdj (z : V) (hz : z ∈ K) : G.Adj y z := by
    rcases mem_insert.mp (hsub hz) with e | hzS
    · rw [e]
      exact (G.adj_comm x y).mp hxy
    · have hnx : z ∈ neighbors G S x := mem_neighbors.mpr ⟨hzS,hK.2.2.1 x hxK z hz (by intro h; exact hxS (h ▸ hzS))⟩
      have hny : z ∈ neighbors G S y := by rw [hyp, ← hxp]; exact hnx
      exact (mem_neighbors.mp hny).2
  have insClique : Clique G (insert y K) := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with e | haK
    · rcases mem_insert.mp hb with e' | hbK
      · exact (hab (e.trans e'.symm)).elim
      · rw [e]
        exact hyAdj b hbK
    · rcases mem_insert.mp hb with e | hbK
      · rw [e]
        exact (G.adj_comm y a).mp (hyAdj a haK)
      · exact hK.2.2.1 a haK b hbK hab
  have hM := hK.2.2.2 (insert y K) (insert_subset_iff.mpr ⟨hyR,hK.2.1⟩) (subset_insert _ _) insClique
  exact hynK (hM ▸ mem_insert_self y K)

theorem profile_powerset_subset (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (S P : Finset V) (hS : SafeLocal G R S) :
    (profileClass G R F S P).powerset ⊆ F := by
  classical
  intro B hB
  have hBT := mem_powerset.mp hB
  apply hF.2.2.2 B
  · intro x hx
    exact (mem_candidates.mp (mem_profileClass.mp (hBT hx)).1).1
  · intro K hKB hK
    by_cases hne : K.Nonempty
    · obtain ⟨x,hxK⟩ := hne
      have hxT := hBT (hKB hxK)
      have hxF := (mem_candidates.mp (mem_profileClass.mp hxT).1).2.2.1
      apply hF.2.2.1 (insert x S) hxF K
      intro y hy
      have hyx : y = x := by
        by_contra hne
        exact profile_independent G R F S P hS y (hBT (hKB hy)) x hxT hne (hK y hy x hxK hne)
      subst y
      exact mem_insert_self x S
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact hF.1

theorem exists_candidate_cover (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (A : Finset V) (hA : A ∈ F) :
    ∃ S ∈ safeFamily G R F, S ⊆ A ∧ A \ S ⊆ candidates G R F S := by
  classical
  let fam := A.powerset.filter (SafeLocal G R)
  have hnon : fam.Nonempty := ⟨∅, by simp [fam, safeLocal_empty]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image fam Finset.card hnon
  have hSA : S ⊆ A := mem_powerset.mp (mem_filter.mp hS).1
  have hsafe := (mem_filter.mp hS).2
  refine ⟨S,mem_safeFamily.mpr ⟨hF.2.2.1 A hA S hSA,hsafe⟩,hSA,?_⟩
  intro x hx
  obtain ⟨hxA,hxS⟩ := mem_sdiff.mp hx
  have hiA : insert x S ⊆ A := insert_subset_iff.mpr ⟨hxA,hSA⟩
  refine mem_candidates.mpr ⟨hF.2.1 A hA hxA,hxS,hF.2.2.1 A hA _ hiA,?_⟩
  intro his
  have hc := hmax (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr hiA,his⟩)
  rw [card_insert_of_notMem hxS] at hc
  omega

theorem profile_edgeCount_zero (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (S P : Finset V) (hS : SafeLocal G R S) (A : Finset V)
    (hA : A ⊆ profileClass G R F S P) : edgeCount G A = 0 := by
  classical
  unfold edgeCount
  apply Finset.sum_eq_zero
  intro x hx
  have he : neighbors G A x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy, hxy⟩ := mem_neighbors.mp hy
    exact profile_independent G R F S P hS x (hA hx) y (hA hy) (G.ne_of_adj hxy) hxy
  simp [he]

end Clique610
