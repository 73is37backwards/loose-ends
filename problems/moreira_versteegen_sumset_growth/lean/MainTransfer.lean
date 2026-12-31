module
public import problems.moreira_versteegen_sumset_growth.lean.SourceStatement
public import problems.moreira_versteegen_sumset_growth.lean.RichStepDatum
public import problems.moreira_versteegen_sumset_growth.lean.RichCubeClaimA

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped ENNReal

/-- Finite iteration of datum extension. The caller must supply the actual
verified extension at every stage (the application in main supplies this from
the relative-product identities, generic pairs, and the proved rich rebasing). -/
theorem cube_datum_iterate {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    {T : ℤ → X → X} {μ : Measure X} {a : X} {h : ℕ → ℕ}
    (hzero : Nonempty (RichCubeDatum T μ a h 0))
    (hstep : ∀ m, RichCubeDatum T μ a h m → Nonempty (RichCubeDatum T μ a h (m+1))) :
    ∀ m, Nonempty (RichCubeDatum T μ a h m) := by
  intro m
  induction m with
  | zero => exact hzero
  | succ m hm =>
      obtain ⟨d⟩ := hm
      exact hstep m d

/-- The literal full-sumset source statement, with the stronger individually
infinite growth limsup. The original source asks only for positive limsup. -/
def GrowthConclusion (A : Set ℕ) (H : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ B : Fin k → Set ℕ,
    (∀ i, limsup (growthRatio H (B i)) atTop = ⊤) ∧
    (∀ i, (B i).Infinite) ∧ (∀ i x, x ∈ B i → 0 < x) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ b : Fin k → ℕ, (∀ i, b i ∈ B i) → (∑ i, b i) ∈ A

/-- Drop optional disjointness and the stronger rate to recover Question 9.6
verbatim for positive H (limsup is taken in the nonnegative extended reals). -/
theorem GrowthConclusion.source {A : Set ℕ} {H : ℕ → ℕ} {k : ℕ}
    (hH : ∀ n : ℕ, 0 < n → 0 < H n) (h : GrowthConclusion A H k) :
    ∃ B : Fin k → Set ℕ,
      (∀ i, 0 < limsup (fun n => (prefixCount (B i) n : ℝ≥0∞) / (H n : ℝ≥0∞)) atTop) ∧
      (∀ i, (B i).Infinite) ∧ (∀ i x, x ∈ B i → 0 < x) ∧
      ∀ b : Fin k → ℕ, (∀ i, b i ∈ B i) → (∑ i, b i) ∈ A := by
  obtain ⟨B,hBr,hBi,hBp,_,hBsum⟩ := h
  refine ⟨B, ?_,hBi,hBp,hBsum⟩
  intro i
  have hr := (prefixRich_iff_limsup H (B i)).mpr (hBr i)
  rw [(prefixRich_limsup_positive H (B i) hH).mp hr]
  simp

/-- Transfer from the enriched cube to the exact source growth and sumset
conclusion. This is only the final step; main obtains the enriched cube by the
nested-box construction, rather than assuming it. -/
theorem growthConclusion_of_cube {X : Type*} [TopologicalSpace X] {k : ℕ}
    (A : Set ℕ) (H : ℕ → ℕ) (T : ℤ → X → X) (a : X) (E : Set X)
    (hzero : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s+t) x = T s (T t x))
    (hcont : ∀ t, Continuous (T t)) (hE : IsOpen E)
    (hreturn : ∀ n : ℕ, 0 < n → T (n:ℤ) a ∈ E → n ∈ A)
    (hk : 0 < k) (y : Cube X k) (hbase : y univ = a) (htop : y ∅ ∈ E)
    (hy : RichCube (fun n => max 1 (H n)) (fun n => T (n:ℤ)) y) :
    GrowthConclusion A H k := by
  let S : ℕ → X → X := fun n => T (n:ℤ)
  have hz : ∀ x, S 0 x = x := hzero
  have ha : ∀ s t x, S (s+t) x = S s (S t x) := by
    intro s t x
    simp only [S,Nat.cast_add,hadd]
  obtain ⟨B,hB,hinf,hpos,hdis,hret⟩ :=
    richCube_sumsets (fun n => max 1 (H n)) S y E hz ha (fun _ => hcont _) hE htop hy
  refine ⟨B, ?_,hinf,hpos,hdis,?_⟩
  · intro i
    apply (prefixRich_iff_limsup H (B i)).mp
    intro r L
    obtain ⟨M,hM,W,hpre,hsub,hcount⟩ := hB i r L
    refine ⟨M,hM,W,hpre,hsub,?_⟩
    simpa using hcount
  · intro b hb
    have hp : 0 < ∑ i, b i := by
      let i : Fin k := ⟨0,hk⟩
      exact lt_of_lt_of_le (hpos i _ (hb i))
        (Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i))
    have ht := hret b hb
    rw [hbase] at ht
    exact hreturn _ hp ht

/-- The final nested-box criterion followed by the finite batch assembly. Claim A
is proved from the actual datum. Only its genuinely analytic Claim B wrapper
remains for the caller (discharged by the Li–Su correlation estimates plus our
rich phase-return and finite simultaneous-selection lemmas). -/
theorem growthConclusion_of_datum {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {T : ℤ → X → X} {μ : Measure X} {a : X} {m : ℕ}
    (A : Set ℕ) (H : ℕ → ℕ)
    (d : RichCubeDatum T μ a (fun n => max 1 (H n)) m) (E : Set X)
    (hzero : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s+t) x = T s (T t x))
    (hcont : ∀ t, Continuous (T t)) (hE : IsOpen E) (hpos : 0 < μ E)
    (hreturn : ∀ n : ℕ, 0 < n → T (n:ℤ) a ∈ E → n ∈ A)
    (hB : BallClaimB (fun n => max 1 (H n)) T d.mass d.w) :
    GrowthConclusion A H (m+1) := by
  let _ : IsProbabilityMeasure d.mass := d.prob
  have hh : ∀ n, 1 ≤ max 1 (H n) := fun _ => le_max_left _ _
  have hA := ballClaimA_of_generic _ hh T d.mass d.w d.rich d.generic
  have hmass : 0 < d.mass ((fun x : Cube X m => x ∅) ⁻¹' E) := by
    have hm := d.vertex ∅
    rw [← hm,Measure.map_apply (continuous_apply _).measurable hE.measurableSet] at hpos
    exact hpos
  obtain ⟨y,hbase,htop,hy⟩ :=
    rich_cube_criterion _ hh T hcont d.mass d.w hA hB E hE hmass
  exact growthConclusion_of_cube A H T a E hzero hadd hcont hE hreturn
    (by omega) y (hbase.trans d.base) htop hy

#print axioms GrowthConclusion.source
#print axioms growthConclusion_of_datum
#print axioms cube_datum_iterate
#print axioms growthConclusion_of_cube

end MoreiraVersteegenGrowth
