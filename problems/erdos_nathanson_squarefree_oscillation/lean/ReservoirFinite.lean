module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Defs
@[expose] public section
namespace SquarefreeOscillation
open scoped BigOperators
open Filter

theorem reservoir_reps_mono {h n : ℕ} {X Y : Set ℕ} (H : X ⊆ Y) :
    reps h X n ⊆ reps h Y n := by
  classical
  intro t ht
  simp only [reps, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
  refine ⟨⟨?_, ht.1.2⟩, ht.2⟩
  intro x hx
  have Hx := ht.1.1 hx
  simp only [initialSegment, Finset.mem_filter] at Hx ⊢
  exact ⟨Hx.1, H Hx.2⟩

theorem reservoir_support_mono {h n : ℕ} {X Y : Set ℕ} (H : X ⊆ Y) :
    support h X n ⊆ support h Y n := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (reservoir_reps_mono H)

theorem reservoir_incident_mono {h n a : ℕ} {X Y : Set ℕ} (H : X ⊆ Y) :
    incident h X n a ⊆ incident h Y n a := by
  classical
  exact Finset.filter_subset_filter _ (reservoir_reps_mono H)

noncomputable def balancedEdges (h : ℕ) (E : Set ℕ) (n : ℕ) (eta : ℝ) :=
  (reps h E n).filter (fun t => ∀ x : ℕ, x ∈ t → eta * n ≤ (x : ℝ))

noncomputable def balancedMaps (h : ℕ) (E : Set ℕ) (n : ℕ) (eta : ℝ) :
    Finset (Fin h → Fin (n+1)) := by
  classical exact Finset.univ.filter (fun a =>
    Function.Injective a ∧ (∀ i, (a i : ℕ) ∈ E ∧ eta * n ≤ (a i : ℕ)) ∧ ∑ i, (a i : ℕ) = n)

def mapSupport {h n : ℕ} (a : Fin h → Fin (n+1)) : Finset ℕ :=
  Finset.univ.image (fun i => (a i : ℕ))

theorem mapSupport_mem {h n : ℕ} {E : Set ℕ} {eta : ℝ} {a : Fin h → Fin (n+1)}
    (ha : a ∈ balancedMaps h E n eta) : mapSupport a ∈ balancedEdges h E n eta := by
  classical
  simp only [balancedMaps, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hi : Function.Injective (fun i => (a i : ℕ)) := fun i j H => ha.1 (Fin.ext H)
  simp only [balancedEdges, reps, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [initialSegment, Finset.mem_filter, Finset.mem_range]
    exact ⟨(a i).isLt, (ha.2.1 i).1⟩
  · simp [mapSupport, Finset.card_image_of_injective _ hi]
  · simpa [mapSupport, Finset.sum_image (fun x _ y _ H => hi H)] using ha.2.2
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (ha.2.1 i).2

theorem balancedMaps_card (h n : ℕ) (E : Set ℕ) (eta : ℝ) :
    (balancedMaps h E n eta).card ≤ (balancedEdges h E n eta).card * h^h := by
  classical
  let g : (a : ↥(balancedMaps h E n eta)) →
      (t : ↥(balancedEdges h E n eta)) × (Fin h → ↥t.val) := fun a =>
    ⟨⟨mapSupport a.val, mapSupport_mem a.property⟩, fun i =>
      ⟨(a.val i : ℕ), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun z : (t : ↥(balancedEdges h E n eta)) × (Fin h → ↥t.val) =>
      ((z.2 i).val : ℕ)) hab
  have H := Fintype.card_le_of_injective g hg
  rw [Fintype.card_sigma] at H
  have cc (t : ↥(balancedEdges h E n eta)) : Fintype.card (Fin h → ↥t.val) = h^h := by
    have Ht := t.property
    simp only [balancedEdges, reps, Finset.mem_filter, Finset.mem_powersetCard] at Ht
    simp [Ht.1.1.2]
  simpa only [cc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id] using H

end SquarefreeOscillation
