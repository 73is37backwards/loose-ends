module

public import problems.vasilyev_harmonic_hyperplanes.lean.Orbit
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace VasilyevReflection

def translationSpan {d : ℕ} (G : Subgroup (EuclideanIso d)) : Submodule ℝ (E d) :=
  Submodule.span ℝ (translationVectors G)

lemma translationVectors_zero {d : ℕ} (G : Subgroup (EuclideanIso d)) :
    0 ∈ translationVectors G := by
  exact ⟨1, G.one_mem, by intro x; simp⟩

lemma translationVectors_add {d : ℕ} {G : Subgroup (EuclideanIso d)} {v w : E d}
    (hv : v ∈ translationVectors G) (hw : w ∈ translationVectors G) :
    v+w ∈ translationVectors G := by
  obtain ⟨g, hg, hgv⟩ := hv
  obtain ⟨h, hh, hhw⟩ := hw
  refine ⟨g*h, G.mul_mem hg hh, ?_⟩
  intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, hgv, hhw]
  abel

lemma translationVectors_neg {d : ℕ} {G : Subgroup (EuclideanIso d)} {v : E d}
    (hv : v ∈ translationVectors G) : -v ∈ translationVectors G := by
  obtain ⟨g, hg, hgv⟩ := hv
  refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
  intro x
  have H := hgv (g⁻¹ x)
  simp at H
  change g.symm x = x + -v
  calc
    g.symm x = (g.symm x + v) + -v := by abel
    _ = x + -v := by rw [← H]

lemma translationVectors_isolated {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (hi : IdentityIsolated G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ translationVectors G, ‖v‖ < ε → v = 0 := by
  obtain ⟨R, ε, hR, hε, h⟩ := hi
  refine ⟨ε, hε, ?_⟩
  intro v hv hsmall
  obtain ⟨g, hg, hgv⟩ := hv
  have hg1 : g = 1 := h g hg (by
    intro x _
    rw [hgv, dist_eq_norm, add_sub_cancel_left]
    exact hsmall)
  have := hgv 0
  rw [hg1] at this
  simpa using this.symm

def translationLattice {d : ℕ} (G : Subgroup (EuclideanIso d)) :
    Submodule ℤ (translationSpan G) :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | (x : E d) ∈ translationVectors G}
    zero_mem' := translationVectors_zero G
    add_mem' := fun hv hw => translationVectors_add hv hw
    neg_mem' := fun hv => translationVectors_neg hv
  }

@[simp] lemma mem_translationLattice {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (v : translationSpan G) :
    v ∈ translationLattice G ↔ (v : E d) ∈ translationVectors G := Iff.rfl

lemma translationLattice_discrete {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (hi : IdentityIsolated G) : DiscreteTopology (translationLattice G) := by
  obtain ⟨ε, hε, h⟩ := translationVectors_isolated hi
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hm := (mem_translationLattice (G:=G) (x : translationSpan G)).mp x.2
  have hz : ((x : translationSpan G) : E d) = 0 := h _ hm (by
    rw [dist_zero_right] at hx
    exact hx)
  apply Subtype.ext
  apply Subtype.ext
  exact hz

lemma translationLattice_spans {d : ℕ} (G : Subgroup (EuclideanIso d)) :
    Submodule.span ℝ (translationLattice G : Set (translationSpan G)) = ⊤ := by
  change Submodule.span ℝ (((↑) : translationSpan G → E d) ⁻¹' translationVectors G) = ⊤
  exact Submodule.span_span_coe_preimage

/-- The actual translation subgroup of an identity-isolated Euclidean group has a real basis of
its real span, relative to which each of its vectors has integer coordinates. The only analytic
input is discreteness, and Mathlib's standard lattice-basis theorem supplies the basis. -/
theorem translation_basis {d : ℕ} (G : Subgroup (EuclideanIso d))
    (hi : IdentityIsolated G) :
    ∃ (r : ℕ) (B : Module.Basis (Fin r) ℝ (translationSpan G)),
      ∀ v ∈ translationVectors G, ∃ n : Fin r → ℤ, v = ∑ i, n i • (B i : E d) := by
  classical
  let L := translationLattice G
  let : DiscreteTopology L := translationLattice_discrete hi
  let : IsZLattice ℝ L := ⟨translationLattice_spans G⟩
  let b := Module.Free.chooseBasis ℤ L
  let : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  let bz := b.reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ L))
  let B := bz.ofZLatticeBasis ℝ L
  refine ⟨_, B, ?_⟩
  intro v hv
  let w : L := ⟨⟨v, Submodule.subset_span hv⟩, hv⟩
  refine ⟨fun i => bz.repr w i, ?_⟩
  have h := bz.sum_repr w
  have he := congrArg (fun x : L => ((x : translationSpan G) : E d)) h
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_smul_of_tower, B, Module.Basis.ofZLatticeBasis_apply] using he.symm

end VasilyevReflection
