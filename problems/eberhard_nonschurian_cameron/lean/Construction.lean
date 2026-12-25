module

public import problems.eberhard_nonschurian_cameron.lean.VertexAut
public import problems.eberhard_nonschurian_cameron.lean.HammingIsometry

/-! Primitive nonschurian Cameron sandwiches of every Johnson rank k ≥ 2.
The intersection coefficients count actual intermediate vertices. The
primitivity and nonschurity conclusions are statements about permutations and
equivalence relations of the full product vertex set, not just coordinate words. -/

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Main
open Johnson Blocks Primitive VertexCounts VertexAut

variable {m k : ℕ}

theorem color_symm (x y : PV m k) : color x y = color y x := by
  apply congrArg (splitLabel ℝ)
  funext i
  exact dist_symm _ _

theorem color_diagonal (x y : PV m k) : color x x = color y y := by
  apply congrArg (splitLabel ℝ)
  funext i
  exact ((dist_zero_iff _ _).mpr rfl).trans ((dist_zero_iff _ _).mpr rfl).symm

theorem color_diagonal_iff (x y z : PV m k) : color x y = color z z ↔ x=y := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := split_histogram_refines (R:=ℝ) _ _ h
    funext j
    apply (dist_zero_iff _ _).mp
    have hh := congrFun hp (p.symm j)
    change dist (z _) (z _) = dist (x _) (y _) at hh
    simpa only [Equiv.apply_symm_apply, (dist_zero_iff _ _).mpr rfl] using hh.symm
  · rintro rfl; exact color_diagonal _ _

theorem color_is_hamming_isometry (φ : Equiv.Perm (PV m k)) (hf : Strong φ) :
    ∀ x y, hammingCount (φ x) (φ y) = hammingCount x y := by
  intro x y
  have eq := sum_label_invariant φ hf (fun a => if a ≠ 0 then (1:ℕ) else 0) x y
  simpa only [hammingCount_sum,ne_eq,dist_zero_iff] using eq

theorem strong_preserves_even (hm : 2*k ≤ m) (hk : 2 ≤ k)
    (φ : Equiv.Perm (PV m k)) (hf : Strong φ) (x y : PV m k) (hxy : EvenAgree x y) :
    EvenAgree (φ x) (φ y) := by
  obtain ⟨a,b,ab⟩ := johnson_nontrivial hm (by omega : 1 ≤ k)
  obtain ⟨π,g,h⟩ := hamming_isometry_decompose φ (color_is_hamming_isometry φ hf) a b ab
  exact even_agree_of_decomposition hm hk φ hf π g h x y hxy

/-- No group, or even an arbitrary set of vertex permutations, has exactly
these pair-orbits. The full strong automorphism group is transitive but
preserves the proper nontrivial equivalence EvenAgree. -/
theorem johnson_sandwich_nonschurian (hm : 2*k+1 ≤ m) (hk : 2 ≤ k)
    (G : Set (Equiv.Perm (PV m k))) :
    ¬ (∀ a b c d : PV m k, color a b = color c d ↔ ∃ φ ∈ G, φ a=c ∧ φ b=d) :=
  nonschurian_of_even_invariant hm hk (strong_preserves_even (by omega) hk) G

open Classical in
noncomputable def intermediateCount (x y : PV m k) (u v : Wrd (Fin (k+1))) : ℕ :=
  (Finset.univ.filter (fun z => color x z = splitLabel ℝ u ∧ color z y = splitLabel ℝ v)).card

/-- All conclusions refer to the explicit four-block relation on tuples of
k-subsets. In particular neither coherence nor an isometry classification is a
hypothesis. Equality of histograms is expressed by the equivalent existence
of a permutation of the positions carrying one finite word to the other. -/
structure IsPrimitiveNonschurianSandwich (m k : ℕ) : Prop where
  constantOnWords : ∀ a b c d : PV m k, relWord dist a b = relWord dist c d → color a b = color c d
  refinesHistogram : ∀ a b c d : PV m k, color a b = color c d →
    ∃ p : Equiv.Perm (Idx k), relWord dist c d = relWord dist a b ∘ p
  diag : ∀ x y z : PV m k, color x y = color z z ↔ x=y
  symmetric : ∀ x y : PV m k, color x y = color y x
  coherent : ∀ x y x' y' : PV m k, ∀ u v : Wrd (Fin (k+1)), color x y=color x' y' →
    intermediateCount x y u v = intermediateCount x' y' u v
  primitive : ∀ R : PV m k → PV m k → Prop, Equivalence R →
    (∀ a b c d, color a b = color c d → R a b → R c d) →
    (∀ a b, R a b ↔ a=b) ∨ ∀ a b, R a b
  transitive : ∀ x y : PV m k, ∃ φ : Equiv.Perm (PV m k), Strong φ ∧ φ x=y
  invariantEquivalence : Equivalence (EvenAgree (m:=m) (k:=k))
  invariant : ∀ φ : Equiv.Perm (PV m k), Strong φ → ∀ x y, EvenAgree x y → EvenAgree (φ x) (φ y)
  nontrivial : (∃ x y : PV m k, EvenAgree x y ∧ x≠y) ∧ (∃ x y : PV m k, ¬EvenAgree x y)
  nonschurian : ∀ G : Set (Equiv.Perm (PV m k)),
    ¬ (∀ a b c d : PV m k, color a b = color c d ↔ ∃ φ ∈ G, φ a=c ∧ φ b=d)

theorem primitive_nonschurian_cameron_sandwich (hk : 2 ≤ k) (hm : 2*k+1 ≤ m) :
    IsPrimitiveNonschurianSandwich m k where
  constantOnWords _ _ _ _ h := congrArg (splitLabel ℝ) h
  refinesHistogram _ _ _ _ h := split_histogram_refines _ _ h
  diag := color_diagonal_iff
  symmetric := color_symm
  coherent x y x' y' u v h := johnson_intermediate_count (by omega) (by omega) x y x' y' u v h
  primitive := johnson_sandwich_primitive hm hk
  transitive := strong_transitive
  invariantEquivalence := even_agree_equivalence
  invariant := strong_preserves_even (by omega) hk
  nontrivial := even_agree_nontrivial (by omega) (by omega)
  nonschurian := johnson_sandwich_nonschurian hm hk

end Cameron.Main
