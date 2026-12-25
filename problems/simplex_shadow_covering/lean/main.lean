module
public import problems.simplex_shadow_covering.lean.Barycentric
public import problems.simplex_shadow_covering.lean.EuclideanSimplex
@[expose] public section
noncomputable section
namespace SimplexShadow
open Set MeasureTheory Finset ChartProjection AffineTransfer
open scoped BigOperators ENNReal

def standardSimplex (n : ℕ) : Set (E n) := realize (Simplex (Fin (n+1)))
def standardOptimal (n : ℕ) : Set (E n) := realize (Body (Fin (n+1)) (optA n))
def euclideanRatio {n : ℕ} (K L : Set (E n)) : ℝ := volume.real K / volume.real L

lemma standard_upper {n : ℕ} (hn : 2≤n) {K : Set (E n)}
    (hc : IsCompact K) (hne : K.Nonempty) (hh : EuclideanHides K (standardSimplex n)) :
    euclideanRatio K (standardSimplex n) ≤ bestRatio n := by
  let B := encode '' K
  have hB : B ⊆ Plane (Fin (n+1)) := encode_plane K
  have hhide : OrthogonalHides B (Simplex (Fin (n+1))) := by
    apply orthogonalHides_iff.mpr
    apply (euclideanHides_realize_iff (L := Simplex (Fin (n+1))) hB (fun _ hx => hx.1)).mp
    rwa [show realize B = K from realize_encode K]
  have H := simplex_shadow_upper hn (hc.image encode_continuous) (hne.image _) hB hhide
  have H' : euclideanRatio K (standardSimplex n) = ratioOf n B := by
    unfold euclideanRatio standardSimplex ratioOf chartVol
    rw [← realize_encode K, volume_real_realize, volume_real_realize]
  exact H' ▸ H

lemma standard_attains {n : ℕ} (hn : 2≤n) :
    EuclideanHides (standardOptimal n) (standardSimplex n) ∧
      euclideanRatio (standardOptimal n) (standardSimplex n) = bestRatio n := by
  refine ⟨model_euclideanHides (optA_pos hn).le, ?_⟩
  unfold standardOptimal standardSimplex euclideanRatio
  rw [volume_real_realize, volume_real_realize]
  exact model_best hn

lemma standard_equality {n : ℕ} (hn : 2≤n) {K : Set (E n)}
    (hc : IsCompact K) (hne : K.Nonempty) (hh : EuclideanHides K (standardSimplex n))
    (he : euclideanRatio K (standardSimplex n) = bestRatio n) :
    ∃ v : E n, (·+v) '' K = standardOptimal n := by
  let B := encode '' K
  have hB : B ⊆ Plane (Fin (n+1)) := encode_plane K
  have hhide : OrthogonalHides B (Simplex (Fin (n+1))) := by
    apply orthogonalHides_iff.mpr
    apply (euclideanHides_realize_iff (L := Simplex (Fin (n+1))) hB (fun _ hx => hx.1)).mp
    rwa [show realize B = K from realize_encode K]
  have H' : euclideanRatio K (standardSimplex n) = ratioOf n B := by
    unfold euclideanRatio standardSimplex ratioOf chartVol
    rw [← realize_encode K, volume_real_realize, volume_real_realize]
  obtain ⟨v,hv,hBv⟩ := simplex_shadow_equality hn (hc.image encode_continuous) (hne.image _) hB hhide (H'.symm.trans he)
  let w := (coord n).symm (Fin.tail v)
  refine ⟨w, ?_⟩
  have hvw : direction (coord n w) = v := by rw [show coord n w = Fin.tail v from (coord n).apply_symm_apply _]; exact direction_tail hv
  have henc (x : E n) : encode (x+w) = encode x+v := by
    unfold encode
    rw [map_add]
    have hb := bary_line (0 : Chart.X n) (coord n w) (coord n x) 0
    simp only [zero_smul, zero_add, zero_mul, add_zero, hvw] at hb
    calc
      Chart.bary (coord n x + coord n w) = Chart.bary (coord n w + coord n x) := congrArg Chart.bary (add_comm _ _)
      _ = Chart.bary (coord n x) + v := hb
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change encode (y+w) ∈ Body (Fin (n+1)) (optA n)
    rw [henc, ← hBv]
    exact ⟨encode y, ⟨y,hy,rfl⟩, rfl⟩
  · intro hx
    change encode x ∈ Body (Fin (n+1)) (optA n) at hx
    rw [← hBv] at hx
    obtain ⟨z,⟨y,hy,rfl⟩,hz⟩ := hx
    exact ⟨y,hy,encode_injective ((henc y).trans hz)⟩

lemma standard_regular {n : ℕ} (hn : 2≤n) :
    IsCompact (standardOptimal n) ∧ Convex ℝ (standardOptimal n) ∧
    (interior (standardOptimal n)).Nonempty := by
  have hn' : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  obtain ⟨hr,hr1,_⟩ := root_props hn
  let c := ((n:ℝ)-1)*optA n/2
  have hc : 2*c=((n:ℝ)-1)*optA n := by dsimp [c]; ring
  have hac : -optA n ≤ c := by dsimp [c]; nlinarith [optA_pos hn, mul_nonneg (sub_nonneg.mpr hn'.le) (optA_pos hn).le]
  have ht : ((n:ℝ)+1)*c < 1 := by
    change ((n:ℝ)+1)*(((n:ℝ)-1)*optA n/2)<1
    rw [optT_eq hn]
    exact ((SimplexShadow.optPoint_props hr hr1).2).trans (by norm_num)
  exact realize_body_regular hc hac ht

/-- The sharp hidden-to-host volume ratio for every full-dimensional Euclidean simplex.
The host is any fixed affine image of the standard simplex; shadows are actual orthogonal projections,
and the volume is Lebesgue measure. Equality forces a translate of the explicit maximizer. -/
theorem affine_simplex_shadow {n : ℕ} (hn : 2≤n) (e : E n ≃ᵃ[ℝ] E n) :
      IsCompact (e '' standardOptimal n) ∧ Convex ℝ (e '' standardOptimal n) ∧
      (interior (e '' standardOptimal n)).Nonempty ∧
      EuclideanHides (e '' standardOptimal n) (e '' standardSimplex n) ∧
      euclideanRatio (e '' standardOptimal n) (e '' standardSimplex n) = bestRatio n ∧
      ∀ K : Set (E n), IsCompact K → K.Nonempty →
        EuclideanHides K (e '' standardSimplex n) →
        euclideanRatio K (e '' standardSimplex n) ≤ bestRatio n ∧
          (euclideanRatio K (e '' standardSimplex n) = bestRatio n ↔
            ∃ v : E n, (·+v) '' K = e '' standardOptimal n) := by
  obtain ⟨hc,hcv,hi⟩ := standard_regular hn
  obtain ⟨hc',hcv',hi'⟩ := affine_image_regular e hc hcv hi
  obtain ⟨hh,hv⟩ := standard_attains hn
  refine ⟨hc',hcv',hi',?_ , ?_,?_⟩
  · rw [euclideanHides_affine_image_iff]; exact hh
  · rw [euclideanRatio, affine_volume_ratio]; exact hv
  · intro K hcK hnK hhK
    let J := e.symm '' K
    have hcJ : IsCompact J := hcK.image e.symm.continuous_of_finiteDimensional
    have hnJ : J.Nonempty := hnK.image _
    have heJ : e '' J = K := by simp only [J, Set.image_image, e.apply_symm_apply, Set.image_id']
    have hhJ : EuclideanHides J (standardSimplex n) :=
      (euclideanHides_affine_image_iff e).mp (by rwa [heJ])
    have hr : euclideanRatio K (e '' standardSimplex n) = euclideanRatio J (standardSimplex n) := by
      rw [← heJ, euclideanRatio, affine_volume_ratio]
      rfl
    refine ⟨hr.trans_le (standard_upper hn hcJ hnJ hhJ), ?_, ?_⟩
    · intro heq
      obtain ⟨d,hd⟩ := standard_equality hn hcJ hnJ hhJ (hr.symm.trans heq)
      refine ⟨e.linear d,?_⟩
      rw [← heJ,← hd]
      have hp (x : E n) : e (x+d) = e x + e.linear d := by simpa [add_comm] using e.map_vadd x d
      ext x; constructor
      · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨j+d,⟨j,hj,rfl⟩,hp j⟩
      · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨e j,⟨j,hj,rfl⟩,(hp j).symm⟩
    · rintro ⟨d,hd⟩
      have H := real_volume_translate K d
      rw [hd] at H
      unfold euclideanRatio
      rw [← H, affine_volume_ratio]
      exact hv

/-- The sharp hidden-to-host volume ratio for every literal full-dimensional Euclidean simplex.
The host is a literal Mathlib affine simplex, the shadows are actual orthogonal projections,
and the volume is Lebesgue measure. Equality forces a translate of the explicit maximizer. -/
theorem arbitrary_simplex_shadow {n : ℕ} (hn : 2≤n) (T : Affine.Simplex ℝ (E n) n) :
    ∃ e : E n ≃ᵃ[ℝ] E n,
      e '' standardSimplex n = convexHull ℝ (range T.points) ∧
      IsCompact (e '' standardOptimal n) ∧ Convex ℝ (e '' standardOptimal n) ∧
      (interior (e '' standardOptimal n)).Nonempty ∧
      EuclideanHides (e '' standardOptimal n) (convexHull ℝ (range T.points)) ∧
      euclideanRatio (e '' standardOptimal n) (convexHull ℝ (range T.points)) = bestRatio n ∧
      ∀ K : Set (E n), IsCompact K → K.Nonempty →
        EuclideanHides K (convexHull ℝ (range T.points)) →
        euclideanRatio K (convexHull ℝ (range T.points)) ≤ bestRatio n ∧
          (euclideanRatio K (convexHull ℝ (range T.points)) = bestRatio n ↔
            ∃ v : E n, (·+v) '' K = e '' standardOptimal n) := by
  obtain ⟨e,he⟩ := arbitrary_simplex_image T
  refine ⟨e,he,?_⟩
  rw [← he]
  exact affine_simplex_shadow hn e

/-- Exact ordinary Euclidean volume ratio of the explicit rational witness. -/
theorem tetrahedral_euclidean_ratio_exact :
    euclideanRatio (realize (Body (Fin 4) (1/32))) (standardSimplex 3) = 597/512 := by
  unfold euclideanRatio standardSimplex
  rw [volume_real_realize, volume_real_realize]
  change ratioOf 3 (Body (Fin 4) (1/32)) = 597/512
  rw [model_ratio (by norm_num : 2≤3) (by norm_num : (0:ℝ)≤1/32)]
  norm_num [SimplexShadow.ratio, max_def]

/-- An admissible convex compact polytope in actual Euclidean three-space disproves
 the proposed 2014 universal sharp value. -/
theorem tetrahedral_euclidean_counterexample :
    ∃ K : Set (E 3), IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      EuclideanHides K (standardSimplex 3) ∧
      (36+28*Real.sqrt 14)/121 < euclideanRatio K (standardSimplex 3) := by
  let K := realize (Body (Fin 4) (1/32))
  have hreg : IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty :=
    realize_body_regular (n := 3) (a := 1/32) (c := 1/32) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K,hreg.1,hreg.2.1,hreg.2.2,model_euclideanHides (by norm_num),?_⟩
  unfold euclideanRatio standardSimplex K
  rw [volume_real_realize, volume_real_realize]
  exact tetrahedral_counterexample.2

#print axioms affine_simplex_shadow
#print axioms arbitrary_simplex_shadow
#print axioms tetrahedral_euclidean_ratio_exact
#print axioms tetrahedral_euclidean_counterexample
end SimplexShadow
