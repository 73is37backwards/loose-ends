module

public import problems.simplex_shadow_covering.lean.AffineTransfer
public import problems.simplex_shadow_covering.lean.Projection
public import problems.simplex_shadow_covering.lean.Chart
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section

namespace SimplexShadow.ChartProjection
open Set MeasureTheory Finset AffineTransfer
open scoped BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coord (n : ℕ) : E n ≃ₗ[ℝ] Chart.X n := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)

def direction {n : ℕ} (u : Chart.X n) : Fin (n+1) → ℝ := Fin.cons (-(∑ i, u i)) u

lemma direction_sum {n : ℕ} (u : Chart.X n) : ∑ i, direction u i = 0 := by
  simp [Fin.sum_univ_succ, direction]

lemma direction_tail {n : ℕ} {u : Fin (n+1) → ℝ} (h : ∑ i, u i = 0) :
    direction (Fin.tail u) = u := by
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  rw [Fin.sum_univ_succ] at h
  simp only [direction, Fin.cons_zero, Fin.tail]
  linarith

lemma bary_tail {n : ℕ} {x : Fin (n+1) → ℝ} (h : ∑ i, x i = 1) :
    Chart.bary (Fin.tail x) = x := by
  funext i
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  rw [Fin.sum_univ_succ] at h
  simp only [Chart.bary, Fin.cons_zero, Fin.tail]
  linarith

lemma range_bary (n : ℕ) : range (@Chart.bary n) = Plane (Fin (n+1)) := by
  ext x
  exact ⟨fun ⟨y,hy⟩ ↦ hy ▸ Chart.bary_sum y, fun h ↦ ⟨Fin.tail x, bary_tail h⟩⟩

lemma direction_ne_zero {n : ℕ} {u : Chart.X n} (hu : u ≠ 0) : direction u ≠ 0 := by
  intro h; apply hu; funext i; exact congrFun h i.succ

lemma bary_line {n : ℕ} (u d x : Chart.X n) (t : ℝ) :
    Chart.bary ((t • u + d) + x) = fun i ↦ Chart.bary x i + direction d i + t * direction u i := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Chart.bary, direction, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · change t * u j + d j + x j = x j + d j + t * u j
    ring

/-- All points of the barycentric affine plane are included, and all Euclidean directions occur. -/
theorem hides_image_bary_iff {n : ℕ} {K L : Set (Chart.X n)} :
    Hides (Chart.bary '' K) (Chart.bary '' L) ↔ LineHides K L := by
  constructor
  · intro h u hu
    obtain ⟨c,_,H⟩ := h (direction u) (direction_sum u) (direction_ne_zero hu)
    refine ⟨Fin.tail c,?_⟩
    intro x hx
    obtain ⟨t,y,hy,he⟩ := H (Chart.bary x) ⟨x,hx,rfl⟩
    refine ⟨t,?_⟩
    have hh : (t • u + Fin.tail c) + x = y := by
      funext i
      have hh := congrFun he i.succ
      change y i = x i + c i.succ + t*u i at hh
      change t * u i + c i.succ + x i = y i
      linarith
    change (t • u + Fin.tail c) + x ∈ L
    rwa [hh]
  · intro h u hsum hu
    have hne : Fin.tail u ≠ 0 := by
      intro he; apply hu
      rw [← direction_tail hsum, he]
      funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
      simp [direction]
    obtain ⟨d,hd⟩ := h (Fin.tail u) hne
    refine ⟨direction d, direction_sum d, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht⟩ := hd x hx
    exact ⟨t, (t • Fin.tail u + d) + x, ht, by rw [bary_line, direction_tail hsum]⟩

/-- The actual hyperplane projections of Euclidean-space bodies in this coordinate model. -/
theorem euclideanHides_coord_iff {n : ℕ} (K L : Set (Chart.X n)) :
    EuclideanHides (coord n ⁻¹' K) (coord n ⁻¹' L) ↔ LineHides K L := by
  rw [euclideanHides_iff]
  have h := lineHides_image_iff (K := coord n ⁻¹' K) (L := coord n ⁻¹' L)
    (coord n).toAffineEquiv
  change LineHides (coord n '' (coord n ⁻¹' K)) (coord n '' (coord n ⁻¹' L)) ↔ _ at h
  rw [Set.image_preimage_eq _ (coord n).surjective, Set.image_preimage_eq _ (coord n).surjective] at h
  exact h.symm

def realize {n : ℕ} (K : Set (Fin (n+1) → ℝ)) : Set (E n) :=
  coord n ⁻¹' (Chart.bary ⁻¹' K)

/-- The chart's unnormalized Euclidean volume agrees exactly with its coordinate Lebesgue volume;
no measurability restrictions are needed because the coordinate change is a measurable equivalence. -/
theorem volume_realize {n : ℕ} (K : Set (Fin (n+1) → ℝ)) :
    volume (realize K) = volume (Chart.bary ⁻¹' K) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv _

theorem volume_real_realize {n : ℕ} (K : Set (Fin (n+1) → ℝ)) :
    volume.real (realize K) = volume.real (Chart.bary ⁻¹' K) :=
  congrArg ENNReal.toReal (volume_realize K)

theorem euclideanHides_realize_iff {n : ℕ} {K L : Set (Fin (n+1) → ℝ)}
    (hK : K ⊆ Plane (Fin (n+1))) (hL : L ⊆ Plane (Fin (n+1))) :
    EuclideanHides (realize K) (realize L) ↔ Hides K L := by
  unfold realize
  rw [euclideanHides_coord_iff, ← hides_image_bary_iff]
  rw [← range_bary] at hK hL
  rw [Set.image_preimage_eq_of_subset hK, Set.image_preimage_eq_of_subset hL]

theorem model_euclideanHides {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    EuclideanHides (realize (Body (Fin (n+1)) a)) (realize (Simplex (Fin (n+1)))) :=
  (euclideanHides_realize_iff (K := Body (Fin (n+1)) a) (L := Simplex (Fin (n+1)))
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)).2 (body_hides a ha)

/-- Euclidean volume scales by the absolute determinant even for nonmeasurable sets,
because the maps in question are equivalences preserving the underlying outer measure up to scale. -/
theorem affine_volume_image {n : ℕ} (e : E n ≃ᵃ[ℝ] E n) (K : Set (E n)) :
    volume (e '' K) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume K := by
  have he (x : E n) : e x = e.linear x + e 0 := by simpa using e.map_vadd 0 x
  have hset : e '' K = (· + (-e 0)) ⁻¹' (e.linear.toLinearMap '' K) := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y,hy,?_⟩
      change e.linear y = e y + -e 0
      rw [he y]; abel
    · rintro ⟨y,hy,hh⟩
      refine ⟨y,hy,?_⟩
      change e.linear y = x + -e 0 at hh
      rw [he y, hh]; abel
  rw [hset, measure_preimage_add_right]
  exact volume.addHaar_image_linearMap _ _

theorem affine_real_volume_image {n : ℕ} (e : E n ≃ᵃ[ℝ] E n) (K : Set (E n)) :
    volume.real (e '' K) = |LinearMap.det e.linear.toLinearMap| * volume.real K := by
  simp only [MeasureTheory.Measure.real, affine_volume_image, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The factor cancels for every affine copy of the host and the competitor.
The division is ordinary real division, as in the main ratio theorem. -/
theorem affine_volume_ratio {n : ℕ} (e : E n ≃ᵃ[ℝ] E n) (K L : Set (E n)) :
    volume.real (e '' K) / volume.real (e '' L) = volume.real K / volume.real L := by
  rw [affine_real_volume_image, affine_real_volume_image]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr e.linear.isUnit_det'.ne_zero)

#print axioms affine_volume_ratio
#print axioms volume_real_realize
#print axioms euclideanHides_realize_iff
#print axioms model_euclideanHides

end SimplexShadow.ChartProjection
