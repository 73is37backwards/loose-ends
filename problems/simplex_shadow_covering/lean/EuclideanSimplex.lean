module

public import problems.simplex_shadow_covering.lean.ChartProjection
public import problems.simplex_shadow_covering.lean.BodyVolume
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section

namespace SimplexShadow.ChartProjection
open Set Finset MeasureTheory AffineTransfer
open scoped BigOperators

/-- Barycentric encoding of points in ordinary Euclidean space. -/
def encode {n : ℕ} (x : E n) : Fin (n+1) → ℝ := Chart.bary (coord n x)

theorem encode_continuous {n : ℕ} : Continuous (@encode n) :=
  (continuous_pi (fun i ↦ chart_bary_continuous i)).comp (coord n).toLinearMap.continuous_of_finiteDimensional

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro x y he; apply (coord n).injective; funext i; exact congrFun he i.succ

theorem encode_plane {n : ℕ} (K : Set (E n)) : encode '' K ⊆ Plane (Fin (n+1)) := by
  rintro _ ⟨x, _, rfl⟩
  exact Chart.bary_sum _

theorem realize_encode {n : ℕ} (K : Set (E n)) : realize (encode '' K) = K :=
  Set.preimage_image_eq _ encode_injective

/-- The nonzero-index coordinates of an arbitrary affine basis give an affine chart. -/
def basisTail {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) : E n →ᵃ[ℝ] Chart.X n :=
  AffineMap.pi fun i ↦ b.coord i.succ

lemma bary_basisTail {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) (x : E n) :
    Chart.bary (basisTail b x) = fun i ↦ b.coord i x :=
  bary_tail (b.sum_coord_apply_eq_one x)

theorem basisTail_bijective {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) :
    Function.Bijective (basisTail b) := by
  constructor
  · intro x y he
    apply b.ext_elem
    have H := congrArg Chart.bary he
    rw [bary_basisTail, bary_basisTail] at H
    exact congrFun H
  · intro y
    refine ⟨univ.affineCombination ℝ b (Chart.bary y), ?_⟩
    funext j
    exact b.coord_apply_combination_of_mem (Finset.mem_univ j.succ) (Chart.bary_sum y)

def normalize {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) : E n ≃ᵃ[ℝ] E n :=
  (AffineEquiv.ofBijective (basisTail_bijective b)).trans (coord n).symm.toAffineEquiv

theorem normalize_mem_iff {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) (x : E n) :
    normalize b x ∈ realize (Simplex (Fin (n+1))) ↔ x ∈ convexHull ℝ (range b) := by
  rw [b.convexHull_eq_nonneg_coord]
  change ((∑ i, Chart.bary (coord n ((coord n).symm (basisTail b x))) i) = 1 ∧
    ∀ i, 0 ≤ Chart.bary (coord n ((coord n).symm (basisTail b x))) i) ↔ ∀ i, 0 ≤ b.coord i x
  rw [(coord n).apply_symm_apply, bary_basisTail]
  exact ⟨And.right, fun hh ↦ ⟨b.sum_coord_apply_eq_one x,hh⟩⟩

theorem affineBasis_simplex_image {n : ℕ} (b : AffineBasis (Fin (n+1)) ℝ (E n)) :
    (normalize b).symm '' realize (Simplex (Fin (n+1))) = convexHull ℝ (range b) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (normalize_mem_iff b _).mp (by simpa using hy)
  · intro h; exact ⟨normalize b x, (normalize_mem_iff b x).mpr h, (normalize b).symm_apply_apply _⟩

/-- A host specified as an actual mathlib full-dimensional simplex, not an affine-image hypothesis. -/
theorem arbitrary_simplex_image {n : ℕ} (T : Affine.Simplex ℝ (E n) n) :
    ∃ e : E n ≃ᵃ[ℝ] E n, e '' realize (Simplex (Fin (n+1))) = convexHull ℝ (range T.points) := by
  let b : AffineBasis (Fin (n+1)) ℝ (E n) :=
    ⟨T.points, T.independent, T.affineSpan_eq_top finrank_euclideanSpace_fin⟩
  exact ⟨(normalize b).symm, affineBasis_simplex_image b⟩

/-- Transfer a sharp or non-sharp bound verified in the barycentric chart to literally
every ordinary Euclidean competitor and every full-dimensional Euclidean simplex. -/
theorem arbitrary_simplex_upper_of_chart {n : ℕ} {C : ℝ}
    (hstd : ∀ (B : Set (Fin (n+1) → ℝ)), IsCompact B → B.Nonempty →
      B ⊆ Plane (Fin (n+1)) → Hides B (Simplex (Fin (n+1))) →
      volume.real (Chart.bary ⁻¹' B) / volume.real (Chart.bary ⁻¹' Simplex (Fin (n+1))) ≤ C)
    (T : Affine.Simplex ℝ (E n) n) (K : Set (E n)) (hc : IsCompact K) (hn : K.Nonempty)
    (hh : EuclideanHides K (convexHull ℝ (range T.points))) :
    volume.real K / volume.real (convexHull ℝ (range T.points)) ≤ C := by
  obtain ⟨e,he⟩ := arbitrary_simplex_image T
  let J := e.symm '' K
  have hcJ : IsCompact J := hc.image e.symm.continuous_of_finiteDimensional
  have hnJ : J.Nonempty := hn.image _
  have heJ : e '' J = K := by
    simp only [J, Set.image_image, e.apply_symm_apply, Set.image_id']
  have hhJ : EuclideanHides J (realize (Simplex (Fin (n+1)))) :=
    (euclideanHides_affine_image_iff e).mp (by rwa [heJ,he])
  have hB := (euclideanHides_realize_iff (encode_plane J)
    (L := Simplex (Fin (n+1))) (fun _ hx ↦ hx.1)).mp (by rwa [realize_encode])
  have h := hstd (encode '' J) (hcJ.image encode_continuous) (hnJ.image _) (encode_plane J) hB
  rw [← volume_real_realize, realize_encode, ← volume_real_realize] at h
  have hr := affine_volume_ratio e J (realize (Simplex (Fin (n+1))))
  rw [heJ, he] at hr
  exact hr.trans_le h

/-- A witness in barycentric coordinates produces a witness with exactly the same ratio
in *every* full-dimensional Euclidean simplex. -/
theorem arbitrary_simplex_attainment_of_chart {n : ℕ} (T : Affine.Simplex ℝ (E n) n)
    (B : Set (Fin (n+1) → ℝ)) (hB : B ⊆ Plane (Fin (n+1))) (hh : Hides B (Simplex (Fin (n+1)))) :
    ∃ K : Set (E n), EuclideanHides K (convexHull ℝ (range T.points)) ∧
      volume.real K / volume.real (convexHull ℝ (range T.points)) =
        volume.real (Chart.bary ⁻¹' B) / volume.real (Chart.bary ⁻¹' Simplex (Fin (n+1))) := by
  obtain ⟨e,he⟩ := arbitrary_simplex_image T
  refine ⟨e '' realize B, ?_, ?_⟩
  · rw [← he, euclideanHides_affine_image_iff]
    exact (euclideanHides_realize_iff hB (L := Simplex (Fin (n+1))) (fun _ hx ↦ hx.1)).mpr hh
  · rw [← he, affine_volume_ratio, volume_real_realize, volume_real_realize]

/-- The three body regularity conditions transport under arbitrary affine equivalences,
even between different coordinate norm choices. -/
theorem affine_image_regular {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ᵃ[ℝ] W) {K : Set V} (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty) :
    IsCompact (e '' K) ∧ Convex ℝ (e '' K) ∧ (interior (e '' K)).Nonempty := by
  refine ⟨hc.image e.continuous_of_finiteDimensional, hv.affine_image e.toAffineMap, ?_⟩
  have H := hi.image (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph
  rwa [(AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.image_interior] at H

theorem realize_body_regular {n : ℕ} {a c : ℝ} (hc : 2*c=((n:ℝ)-1)*a)
    (hac : -a ≤ c) (ht : ((n:ℝ)+1)*c < 1) :
    IsCompact (realize (Body (Fin (n+1)) a)) ∧ Convex ℝ (realize (Body (Fin (n+1)) a)) ∧
      (interior (realize (Body (Fin (n+1)) a))).Nonempty := by
  have he : realize (Body (Fin (n+1)) a) = (coord n).symm '' Chart.body n a c := by
    change (coord n) ⁻¹' (Chart.bary ⁻¹' _) = _
    rw [chart_model_eq n a c hc]
    exact ((coord n).toEquiv.symm.image_eq_preimage_symm _).symm
  rw [he]
  exact affine_image_regular (coord n).symm.toAffineEquiv (chart_model_compact n a c)
    (chart_model_convex n a c) (chart_model_interior n hac ht)

/-- A tangent translation equality in barycentric coordinates is an ordinary Euclidean
translation equality, including after any affine change to the host simplex. -/
theorem affine_translate_of_bary {n : ℕ} (e : E n ≃ᵃ[ℝ] E n) (J : Set (E n))
    {M : Set (Fin (n+1) → ℝ)} {v : Fin (n+1) → ℝ} (hv : ∑ i, v i = 0)
    (heq : (·+v) '' (encode '' J) = M) :
    ∃ z : E n, (·+z) '' (e '' J) = e '' realize M := by
  let d : E n := (coord n).symm (Fin.tail v)
  have he (x : E n) : encode (x+d) = encode x+v := by
    unfold encode; rw [map_add]
    change Chart.bary (coord n x + coord n ((coord n).symm (Fin.tail v))) = _
    rw [(coord n).apply_symm_apply]
    rw [add_comm (coord n x) (Fin.tail v)]
    funext j
    simpa only [zero_smul, zero_add, zero_mul, add_zero, direction_tail hv, Pi.add_apply] using
      congrFun (bary_line (0 : Chart.X n) (Fin.tail v) (coord n x) 0) j
  have h0 : (·+v) '' (encode '' J) = encode '' ((·+d) '' J) := by
    ext x; constructor
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨j+d,⟨j,hj,rfl⟩,he j⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨encode j,⟨j,hj,rfl⟩,(he j).symm⟩
  rw [h0] at heq
  have h1 := congrArg realize heq
  rw [realize_encode] at h1
  refine ⟨e.linear d,?_⟩
  rw [← h1]
  have he' (x : E n) : e (x+d) = e x + e.linear d := by
    simpa [add_comm] using e.map_vadd x d
  ext x; constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨j+d,⟨j,hj,rfl⟩,he' j⟩
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩; exact ⟨e j,⟨j,hj,rfl⟩,(he' j).symm⟩

/-- The equality classification transfers for *any fixed choice* of affine
identification of the host: the witness is an ordinary translation in Euclidean space. -/
theorem affine_host_equality_of_chart {n : ℕ} {C : ℝ} {M : Set (Fin (n+1) → ℝ)}
    (hstd : ∀ (B : Set (Fin (n+1) → ℝ)), IsCompact B → B.Nonempty →
      B ⊆ Plane (Fin (n+1)) → Hides B (Simplex (Fin (n+1))) →
      volume.real (Chart.bary ⁻¹' B) / volume.real (Chart.bary ⁻¹' Simplex (Fin (n+1))) = C →
      ∃ v : Fin (n+1) → ℝ, (∑ i, v i) = 0 ∧ (·+v) '' B = M)
    (e : E n ≃ᵃ[ℝ] E n) (K : Set (E n)) (hc : IsCompact K) (hn : K.Nonempty)
    (hh : EuclideanHides K (e '' realize (Simplex (Fin (n+1)))))
    (hr : volume.real K / volume.real (e '' realize (Simplex (Fin (n+1)))) = C) :
    ∃ z : E n, (·+z) '' K = e '' realize M := by
  let J := e.symm '' K
  have hcJ : IsCompact J := hc.image e.symm.continuous_of_finiteDimensional
  have hnJ : J.Nonempty := hn.image _
  have heJ : e '' J = K := by
    simp only [J, Set.image_image, e.apply_symm_apply, Set.image_id']
  have hhJ : EuclideanHides J (realize (Simplex (Fin (n+1)))) :=
    (euclideanHides_affine_image_iff e).mp (by rwa [heJ])
  have hB := (euclideanHides_realize_iff (encode_plane J)
    (L := Simplex (Fin (n+1))) (fun _ hx ↦ hx.1)).mp (by rwa [realize_encode])
  have hratio := affine_volume_ratio e J (realize (Simplex (Fin (n+1))))
  rw [heJ] at hratio
  have hval : volume.real (Chart.bary ⁻¹' (encode '' J)) /
      volume.real (Chart.bary ⁻¹' Simplex (Fin (n+1))) = C := by
    rw [← volume_real_realize, realize_encode, ← volume_real_realize]
    exact hratio.symm.trans hr
  obtain ⟨v,hv,heq⟩ := hstd (encode '' J) (hcJ.image encode_continuous) (hnJ.image _)
    (encode_plane J) hB hval
  simpa only [heJ] using affine_translate_of_bary e J hv heq

theorem real_volume_translate {n : ℕ} (K : Set (E n)) (d : E n) :
    volume.real ((·+d) '' K) = volume.real K := by
  have hs : (·+d) '' K = (·+(-d)) ⁻¹' K := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro hx; exact ⟨x+-d,hx,by abel⟩
  rw [hs, MeasureTheory.Measure.real, measure_preimage_add_right]
  rfl

#print axioms affine_host_equality_of_chart
#print axioms real_volume_translate
#print axioms affine_translate_of_bary
#print axioms realize_body_regular
#print axioms arbitrary_simplex_upper_of_chart
#print axioms arbitrary_simplex_attainment_of_chart
#print axioms arbitrary_simplex_image
#print axioms realize_encode

end SimplexShadow.ChartProjection
