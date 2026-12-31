module
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import problems.moreira_versteegen_sumset_growth.lean.RichStepGeometry

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Li–Su Definition 2.21, with Følner times augmented by their original rich
positive-prefix endpoints. The zero-digit convention puts the base at `univ`. -/
structure RichCubeDatum (T : ℤ → X → X) (μ : Measure X) (a : X)
    (h : ℕ → ℕ) (m : ℕ) where
  w : Cube X m
  mass : Measure (Cube X m)
  F : ℕ → Finset ℤ
  M : ℕ → ℕ
  prob : IsProbabilityMeasure mass
  ergodic : Ergodic (cubeAction T 1) mass
  rich : RichSequence h F M
  generic : Generic (cubeAction T) w F mass
  base : w univ = a
  vertex : ∀ Z : Finset (Fin m), mass.map (fun v => v Z) = μ
  face : ∀ i : Fin m, mass.map (cubeLower i) = mass.map (cubeUpper i)
  upperSupport : ∀ i : Fin m, cubeUpper i w ∈ (mass.map (cubeUpper i)).support

omit [SecondCountableTopology X] in
/-- The zero-dimensional datum from a generic point, without changing its times. -/
theorem cube_datum_zero (T : ℤ → X → X) (hT : ∀ t, Continuous (T t))
    (μ : Measure X) [IsProbabilityMeasure μ] (a : X) (h : ℕ → ℕ)
    (F : ℕ → Finset ℤ) (M : ℕ → ℕ) (hr : RichSequence h F M)
    (he : Ergodic (T 1) μ) (hg : Generic T a F μ) :
    Nonempty (RichCubeDatum T μ a h 0) := by
  let p : X → Cube X 0 := fun x _ => x
  have hp : Continuous p := continuous_pi fun _ => continuous_id
  have hpmp : MeasurePreserving p μ (μ.map p) := ⟨hp.measurable,rfl⟩
  refine ⟨⟨p a, μ.map p, F, M, (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 inferInstance,
    hpmp.ergodic_of_ergodic_semiconj he (continuous_cubeAction T 1 (hT 1)).measurable (fun _ => rfl),
    hr, generic_map hg p hp (fun _ _ => rfl), rfl, ?_, ?_, ?_⟩⟩
  · intro Z
    rw [Measure.map_map ((continuous_apply Z).measurable) hp.measurable]
    exact Measure.map_id
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

/-- Core of the unchanged relative-product part of Li–Su Proposition 2.23.
`J x` is their relative product `J^λ_(κ(x)-d)`. Its two marginals, face-image
identity, a.e. ergodicity and a.e. upper-face support are the precise outputs of
Lemmas 2.13–2.15, 2.17 and 2.19. The generic pair theorem supplies one common
subsequence, fixed before selecting x. The conclusion follows by an actual
finite intersection of conull requirements and map identities (D1–D4). -/
theorem cube_datum_step_pairs {T : ℤ → X → X} {μ : Measure X} {a : X}
    {h : ℕ → ℕ} {m : ℕ} (d : RichCubeDatum T μ a h m)
    (hT : ∀ t, Continuous (T t))
    (G : ℕ → Finset ℤ) (N σ : ℕ → ℕ) (hr : RichSequence h G N) (hσ : StrictMono σ)
    (J : Cube X m → Measure (Cube X m × Cube X m))
    (hJprob : ∀ x, IsProbabilityMeasure (J x))
    (hJmarg : ∀ x, (J x).map Prod.fst = d.mass ∧ (J x).map Prod.snd = d.mass)
    (hJface : ∀ i x, (J x).map (facePairMap (cubeLower i)) = (J x).map (facePairMap (cubeUpper i)))
    (hJerg : ∀ᵐ x ∂d.mass, Ergodic (pairAction (cubeAction T) 1) (J x))
    (hJgen : ∀ᵐ x ∂d.mass, Generic (pairAction (cubeAction T)) (d.w,x) (G ∘ σ) (J x))
    (hJsupp : ∀ i, ∀ᵐ x ∂d.mass,
      (cubeUpper i d.w,cubeUpper i x) ∈ ((J x).map (facePairMap (cubeUpper i))).support) :
    Nonempty (RichCubeDatum T μ a h (m+1)) := by
  let _ : IsProbabilityMeasure d.mass := d.prob
  have haes : ∀ᵐ x ∂d.mass, x ∈ d.mass.support := Measure.support_mem_ae
  have haefaces : ∀ᵐ x ∂d.mass, ∀ i, (cubeUpper i d.w,cubeUpper i x) ∈ ((J x).map (facePairMap (cubeUpper i))).support := ae_all_iff.mpr hJsupp
  obtain ⟨x, hxe, hxg, hxs, hxf⟩ := (hJerg.and (hJgen.and (haes.and haefaces))).exists
  let f := cubeExtend (X:=X) (m:=m)
  have hf : Continuous f := continuous_cubeExtend
  let _ : IsProbabilityMeasure (J x) := hJprob x
  have hfmp : MeasurePreserving f (J x) ((J x).map f) := ⟨hf.measurable,rfl⟩
  have hfe : ∀ t p, f (pairAction (cubeAction T) t p) = cubeAction T t (f p) := cubeExtend_equivariant T
  refine ⟨⟨f (d.w,x), (J x).map f, G ∘ σ, N ∘ σ, (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 inferInstance,
    hfmp.ergodic_of_ergodic_semiconj hxe (continuous_cubeAction T 1 (hT 1)).measurable (hfe 1),
    hr.comp hσ, generic_map hxg f hf hfe, ?_, ?_, ?_, ?_⟩⟩
  · simpa [f,cubeExtend] using d.base
  · intro Z
    rw [Measure.map_map (continuous_apply Z).measurable hf.measurable]
    by_cases hz : 0 ∈ Z
    · have heq : (fun v : Cube X (m+1) => v Z) ∘ f = (fun v : Cube X m => v (dropZero Z)) ∘ Prod.fst := by
        funext p; simp [f,cubeExtend,hz]
      have hm : Measurable (fun v : Cube X m => v (dropZero Z)) := (continuous_apply (dropZero Z)).measurable
      rw [heq, ← Measure.map_map hm measurable_fst, (hJmarg x).1]
      exact d.vertex _
    · have heq : (fun v : Cube X (m+1) => v Z) ∘ f = (fun v : Cube X m => v (dropZero Z)) ∘ Prod.snd := by
        funext p; simp [f,cubeExtend,hz]
      have hm : Measurable (fun v : Cube X m => v (dropZero Z)) := (continuous_apply (dropZero Z)).measurable
      rw [heq, ← Measure.map_map hm measurable_snd, (hJmarg x).2]
      exact d.vertex _
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Measure.map_map (continuous_cubeLower _).measurable hf.measurable,
        Measure.map_map (continuous_cubeUpper _).measurable hf.measurable]
      have hL : cubeLower 0 ∘ f = newFace ∘ Prod.fst := funext cubeLower_new
      have hU : cubeUpper 0 ∘ f = newFace ∘ Prod.snd := funext cubeUpper_new
      rw [hL,hU, ← Measure.map_map continuous_newFace.measurable measurable_fst,
        ← Measure.map_map continuous_newFace.measurable measurable_snd, (hJmarg x).1,(hJmarg x).2]
    · rw [Measure.map_map (continuous_cubeLower _).measurable hf.measurable,
        Measure.map_map (continuous_cubeUpper _).measurable hf.measurable]
      have hL : cubeLower j.succ ∘ f = oldFaceExtend j ∘ facePairMap (cubeLower j) := funext (cubeLower_old j)
      have hU : cubeUpper j.succ ∘ f = oldFaceExtend j ∘ facePairMap (cubeUpper j) := funext (cubeUpper_old j)
      rw [hL,hU, ← Measure.map_map (continuous_oldFaceExtend j).measurable (continuous_facePairMap _ (continuous_cubeLower j)).measurable,
        ← Measure.map_map (continuous_oldFaceExtend j).measurable (continuous_facePairMap _ (continuous_cubeUpper j)).measurable, hJface j x]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Measure.map_map (continuous_cubeUpper _).measurable hf.measurable]
      have hU : cubeUpper 0 ∘ f = newFace ∘ Prod.snd := funext cubeUpper_new
      rw [hU, ← Measure.map_map continuous_newFace.measurable measurable_snd, (hJmarg x).2, cubeUpper_new]
      exact support_map_of_continuous hxs newFace continuous_newFace
    · rw [Measure.map_map (continuous_cubeUpper _).measurable hf.measurable]
      have hU : cubeUpper j.succ ∘ f = oldFaceExtend j ∘ facePairMap (cubeUpper j) := funext (cubeUpper_old j)
      rw [hU, ← Measure.map_map (continuous_oldFaceExtend j).measurable
        (continuous_facePairMap _ (continuous_cubeUpper j)).measurable, cubeUpper_old]
      exact support_map_of_continuous (hxf j) (oldFaceExtend j) (continuous_oldFaceExtend j)

end MoreiraVersteegenGrowth
