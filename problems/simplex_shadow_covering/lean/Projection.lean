module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SimplexShadow
open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def Plane (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | ∑ i, x i = 1}

def Simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∑ i, x i = 1) ∧ ∀ i, 0 ≤ x i}

/-- The lift of translated shadow containment in every quotient along a line. -/
def Hides (K L : Set (ι → ℝ)) : Prop :=
  ∀ u : ι → ℝ, (∑ i, u i) = 0 → u ≠ 0 →
    ∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, ∃ t : ℝ, (fun i ↦ x i + c i + t * u i) ∈ L

open Classical in
/-- The direction between two coordinate vertices of the standard simplex. -/
noncomputable def EdgeDirection (i j : ι) (k : ι) : ℝ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0)

private lemma edge_sum (i j : ι) : ∑ k, EdgeDirection i j k = 0 := by
  classical
  simp [EdgeDirection, sum_sub_distrib]

omit [Fintype ι] in
private lemma edge_ne {i j : ι} (hij : i ≠ j) : EdgeDirection i j ≠ 0 := by
  classical
  intro e
  simpa [EdgeDirection,hij] using congrFun e i

/-- Translated coverage in the finite family of simplex edge directions. -/
def EdgeHides (K L : Set (ι → ℝ)) : Prop :=
  ∀ i j : ι, i ≠ j →
    ∃ c : ι → ℝ, (∑ k, c k) = 0 ∧
      ∀ x ∈ K, ∃ t : ℝ, (fun k ↦ x k + c k + t * EdgeDirection i j k) ∈ L

theorem hides_edgeHides {K L : Set (ι → ℝ)} (h : Hides K L) : EdgeHides K L :=
  fun i j hij ↦ h (EdgeDirection i j) (edge_sum i j) (edge_ne hij)

def Body (ι : Type*) [Fintype ι] (a : ℝ) : Set (ι → ℝ) :=
  {x | (∑ i, x i = 1) ∧ (∀ i, -a ≤ x i) ∧
    ∀ i j, i ≠ j → ((Fintype.card ι : ℝ) - 2) * a ≤ x i + x j}

private lemma abs_le_half_sum {u : ι → ℝ} (hu : ∑ j, u j = 0) (i : ι) :
    |u i| ≤ (∑ j, |u j|) / 2 := by
  classical
  by_cases hi : 0 ≤ u i
  · have H := Finset.single_le_sum
      (s := (univ : Finset ι)) (f := fun j ↦ |u j| + u j)
      (fun j _ ↦ by linarith [neg_abs_le (u j)]) (mem_univ i)
    simp only [Finset.sum_add_distrib, hu, add_zero, abs_of_nonneg hi] at H ⊢
    linarith
  · have H := Finset.single_le_sum
      (s := (univ : Finset ι)) (f := fun j ↦ |u j| - u j)
      (fun j _ ↦ sub_nonneg.mpr (le_abs_self (u j))) (mem_univ i)
    simp only [Finset.sum_sub_distrib, hu, sub_zero, abs_of_neg (lt_of_not_ge hi)] at H ⊢
    linarith

/-- Every model polytope hides in the standard simplex, by explicit quotient translations. -/
theorem body_hides [Nonempty ι] (a : ℝ) (ha : 0 ≤ a) : Hides (Body ι a) (Simplex ι) := by
  classical
  intro u hu hne
  let h : ℝ := (∑ j, |u j|) / 2
  have hb (i : ι) : |u i| ≤ h := abs_le_half_sum hu i
  have hh : 0 < h := by
    by_contra! hle
    apply hne
    funext j
    exact abs_eq_zero.mp (le_antisymm ((hb j).trans hle) (abs_nonneg _))
  let C : ℝ := (Fintype.card ι : ℝ) * a
  let l := C / (2 * h)
  have hl : 0 ≤ l := by dsimp [l,C]; positivity
  have hlh : 2 * h * l = C := by dsimp [l]; field_simp
  let c : ι → ℝ := fun i ↦ a - l * |u i|
  have hc : ∑ i, c i = 0 := by
    simp only [c, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    change (Fintype.card ι : ℝ) * a - l * (∑ j, |u j|) = 0
    dsimp [C,h] at hlh
    linarith
  refine ⟨c,hc,?_⟩
  intro x hx
  obtain ⟨hxsum,hxl,hxpair⟩ := hx
  let y (i : ι) := x i + a
  have hy (i : ι) : 0 ≤ y i := by dsimp [y]; linarith [hxl i]
  have hpair (p q : ι) (hp : 0 < u p) (hq : u q < 0) :
      2 * l ≤ y p / u p + y q / (-u q) := by
    have hpq : p ≠ q := by intro e; subst q; linarith
    have H := hxpair p q hpq
    have hp' : u p ≤ h := by simpa [abs_of_pos hp] using hb p
    have hq' : -u q ≤ h := by simpa [abs_of_neg hq] using hb q
    have H₁ : y p / h ≤ y p / u p := div_le_div_of_nonneg_left (hy p) hp hp'
    have H₂ : y q / h ≤ y q / (-u q) :=
      div_le_div_of_nonneg_left (hy q) (neg_pos.mpr hq) hq'
    have H₃ : 2 * l ≤ (y p + y q) / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [y]
      dsimp [C] at hlh
      nlinarith
    rw [add_div] at H₃
    linarith
  let lower (j : ι) := if 0 < u j then l - y j / u j else -l
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (univ : Finset ι) lower univ_nonempty
  let t := lower k
  refine ⟨t, ?_, ?_⟩
  · simp only [sum_add_distrib, ← mul_sum, hxsum, hc, hu, mul_zero, add_zero]
  · intro j
    obtain hj | hj | hj := lt_trichotomy (u j) 0
    · have hle : t ≤ y j / (-u j) - l := by
        dsimp [t,lower]
        split_ifs with hk'
        · linarith [hpair k j hk' hj]
        · linarith [div_nonneg (hy j) (le_of_lt (neg_pos.mpr hj))]
      have H : (t+l)*(-u j) ≤ y j :=
        (le_div_iff₀ (neg_pos.mpr hj)).mp (by linarith)
      dsimp [y] at H
      dsimp [c]; rw [abs_of_neg hj]; nlinarith
    · dsimp [c]; rw [hj]; simp; linarith [hxl j]
    · have HL : l - y j / u j ≤ t := by
        simpa [lower, hj, t] using hk j (mem_univ j)
      have H : (l-t)*u j ≤ y j :=
        (le_div_iff₀ hj).mp (by linarith)
      dsimp [y] at H
      dsimp [c]; rw [abs_of_pos hj]; nlinarith

/-- The converse inequality is witnessed already in the direction of the complementary edge. -/
private lemma pair_of_minima {K : Set (ι → ℝ)} (hK : EdgeHides K (Simplex ι))
    (m : ι → ℝ) (hm : ∀ i, ∃ x ∈ K, x i = m i)
    {x : ι → ℝ} (hx : x ∈ K) {i j : ι} (hij : i ≠ j) :
    0 ≤ x i + x j + (∑ k, m k) - m i - m j := by
  classical
  let u := EdgeDirection i j
  have hu : ∑ k, u k = 0 := edge_sum i j
  obtain ⟨c,hc,h⟩ := hK i j hij
  obtain ⟨t,_,ht⟩ := h x hx
  let g (k : ι) := m k + c k + t * u k +
    (if k = i then x i - m i else 0) + (if k = j then x j - m j else 0)
  have H (k : ι) : 0 ≤ g k := by
    by_cases hki : k = i
    · subst k
      simp [g,hij]
      linarith [ht i]
    by_cases hkj : k = j
    · subst k
      simp [g,hij.symm]
      linarith [ht j]
    · obtain ⟨w,hw,hmw⟩ := hm k
      obtain ⟨s,_,hs⟩ := h w hw
      have uk : EdgeDirection i j k = 0 := by simp [EdgeDirection,hki,hkj]
      simpa [g,hki,hkj,u,uk,hmw] using hs k
  have H' := Finset.sum_nonneg (s := (univ : Finset ι)) (fun k _ ↦ H k)
  simp only [g, sum_add_distrib, ← mul_sum, hu, hc, add_zero, mul_zero,
    sum_ite_eq', mem_univ, ite_true] at H'
  linarith

/-- The edge shadows alone force containment up to translation in a model body. -/
theorem edgeHides_translated_subset_body [Nonempty ι] {K : Set (ι → ℝ)} (hcomp : IsCompact K)
    (hne : K.Nonempty) (hplane : K ⊆ Plane ι) (hK : EdgeHides K (Simplex ι)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, (fun i ↦ x i + c i) ∈ Body ι a := by
  classical
  have hmin (i : ι) := hcomp.exists_isMinOn hne (continuous_apply i).continuousOn
  choose z hz hzmin using hmin
  let m (i : ι) := z i i
  have hm (i : ι) : ∃ x ∈ K, x i = m i := ⟨z i,hz i,rfl⟩
  let M := (∑ i, m i) / (Fintype.card ι : ℝ)
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hM : (Fintype.card ι : ℝ) * M = ∑ i, m i := by dsimp [M]; field_simp
  let c (i : ι) := M - m i
  have hc : ∑ i, c i = 0 := by
    simp only [c,sum_sub_distrib, sum_const, card_univ,nsmul_eq_mul,hM,sub_self]
  refine ⟨max 0 (-M), le_max_left _ _, c, hc, ?_⟩
  intro x hx
  have hs : ∑ i, x i = 1 := hplane hx
  refine ⟨by simpa only [sum_add_distrib,hc,add_zero] using hs, ?_, ?_⟩
  · intro i
    have h := (hzmin i) hx
    change m i ≤ x i at h
    dsimp [c]; linarith [le_max_right (0:ℝ) (-M)]
  · intro i j hij
    have H := pair_of_minima hK m hm hx hij
    by_cases hsign : 0 ≤ M
    · rw [max_eq_left (by linarith : -M ≤ 0),mul_zero]
      have h₁ := (hzmin i) hx
      have h₂ := (hzmin j) hx
      change m i ≤ x i at h₁
      change m j ≤ x j at h₂
      dsimp [c]; linarith
    · rw [max_eq_right (by linarith : 0 ≤ -M)]
      dsimp [c]; nlinarith

theorem translated_subset_body_hides [Nonempty ι] {K : Set (ι → ℝ)}
    (H : ∃ a : ℝ, 0 ≤ a ∧ ∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, (fun i ↦ x i + c i) ∈ Body ι a) :
    Hides K (Simplex ι) := by
  obtain ⟨a,ha,c,hc,h⟩ := H
  intro u hu hne'
  obtain ⟨v,hv,hvK⟩ := body_hides (ι := ι) a ha u hu hne'
  refine ⟨fun i ↦ c i + v i, by simp only [sum_add_distrib, hc,hv,add_zero], ?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := hvK (fun i ↦ x i + c i) (h x hx)
  exact ⟨t, by simpa only [add_assoc] using ht⟩


/-- Testing only the edge directions of the simplex is sufficient for all shadows. -/
theorem edgeHides_iff_hides [Nonempty ι] {K : Set (ι → ℝ)} (hcomp : IsCompact K)
    (hne : K.Nonempty) (hplane : K ⊆ Plane ι) :
    EdgeHides K (Simplex ι) ↔ Hides K (Simplex ι) :=
  ⟨fun h ↦ translated_subset_body_hides (edgeHides_translated_subset_body hcomp hne hplane h),
   hides_edgeHides⟩

/-- For every compact nonempty set in the barycentric plane, projection containment is
equivalent to fitting by translation inside one of the model bodies. Convexity is not needed. -/
theorem hides_iff_translated_subset_body [Nonempty ι] {K : Set (ι → ℝ)} (hcomp : IsCompact K)
    (hne : K.Nonempty) (hplane : K ⊆ Plane ι) :
    Hides K (Simplex ι) ↔ ∃ a : ℝ, 0 ≤ a ∧ ∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, (fun i ↦ x i + c i) ∈ Body ι a :=
  ⟨fun h ↦ edgeHides_translated_subset_body hcomp hne hplane (hides_edgeHides h),
    translated_subset_body_hides⟩

#print axioms edgeHides_iff_hides
#print axioms body_hides
#print axioms hides_iff_translated_subset_body


/-- Euclidean dot product in barycentric ambient coordinates. -/
def dot (u x : ι → ℝ) : ℝ := ∑ i, x i * u i

/-- Coordinate formula for the orthogonal projection onto the hyperplane perpendicular to u. -/
noncomputable def project (u x : ι → ℝ) : ι → ℝ := fun i ↦ x i - dot u x / dot u u * u i

/-- Literal translated inclusion of orthogonal images; the translation is both tangent
to the barycentric plane and perpendicular to the projection direction. -/
def OrthogonalHides (K L : Set (ι → ℝ)) : Prop :=
  ∀ u : ι → ℝ, (∑ i, u i) = 0 → u ≠ 0 →
    ∃ v : ι → ℝ, (∑ i, v i) = 0 ∧ dot u v = 0 ∧
      ∀ x ∈ K, ∃ y ∈ L, ∀ i, project u y i = project u x i + v i

private lemma dot_self_ne_zero {u : ι → ℝ} (hu : u ≠ 0) : dot u u ≠ 0 := by
  intro he
  apply hu
  funext i
  have H := Finset.single_le_sum (s := (univ : Finset ι)) (f := fun j ↦ u j * u j)
    (fun j _ ↦ mul_self_nonneg (u j)) (mem_univ i)
  change u i * u i ≤ dot u u at H
  rw [he] at H
  change u i = 0
  nlinarith [sq_nonneg (u i)]

private lemma dot_project_eq_zero (u x : ι → ℝ) (hu : u ≠ 0) :
    dot u (project u x) = 0 := by
  change (∑ i, (x i - dot u x / dot u u * u i) * u i) = 0
  simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  change dot u x - dot u x / dot u u * dot u u = 0
  field_simp [dot_self_ne_zero hu]; ring

private lemma dot_add_line (u x c : ι → ℝ) (t : ℝ) :
    dot u (fun i ↦ x i + c i + t * u i) = dot u x + dot u c + t * dot u u := by
  simp only [dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

/-- Directionwise equivalence of literal orthogonal image containment and quotient containment. -/
private theorem orthogonalDirection_iff {K L : Set (ι → ℝ)} (u : ι → ℝ)
    (hsum : ∑ i, u i = 0) (hne : u ≠ 0) :
    (∃ v : ι → ℝ, (∑ i, v i) = 0 ∧ dot u v = 0 ∧
      ∀ x ∈ K, ∃ y ∈ L, ∀ i, project u y i = project u x i + v i) ↔
    (∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, ∃ t : ℝ, (fun i ↦ x i + c i + t * u i) ∈ L) := by
  constructor
  · intro H
    obtain ⟨v,hv,_,h⟩ := H
    refine ⟨v,hv,?_⟩
    intro x hx
    obtain ⟨y,hy,hy'⟩ := h x hx
    refine ⟨dot u y / dot u u - dot u x / dot u u,?_⟩
    have e : (fun i ↦ x i + v i + (dot u y / dot u u - dot u x / dot u u) * u i) = y := by
      funext i
      have Q := hy' i
      dsimp only [project] at Q
      linarith
    rwa [e]
  · intro H
    obtain ⟨c,hc,h⟩ := H
    refine ⟨project u c, ?_, dot_project_eq_zero u c hne, ?_⟩
    · simp only [project,sum_sub_distrib,← mul_sum,hsum,hc,mul_zero,sub_zero]
    · intro x hx
      obtain ⟨t,ht⟩ := h x hx
      refine ⟨fun i ↦ x i + c i + t * u i,ht,?_⟩
      intro i
      simp only [project,dot_add_line]
      field_simp [dot_self_ne_zero hne]; ring

/-- Equivalence with actual Euclidean shadow containment; no geometric premise. -/
theorem orthogonalHides_iff {K L : Set (ι → ℝ)} : OrthogonalHides K L ↔ Hides K L := by
  exact ⟨fun h u hsum hne ↦ (orthogonalDirection_iff u hsum hne).mp (h u hsum hne),
    fun h u hsum hne ↦ (orthogonalDirection_iff u hsum hne).mpr (h u hsum hne)⟩

/-- Literal translated orthogonal image containment in each simplex edge direction. -/
def EdgeOrthogonalHides (K L : Set (ι → ℝ)) : Prop :=
  ∀ i j : ι, i ≠ j →
    ∃ v : ι → ℝ, (∑ k, v k) = 0 ∧ dot (EdgeDirection i j) v = 0 ∧
      ∀ x ∈ K, ∃ y ∈ L, ∀ k,
        project (EdgeDirection i j) y k = project (EdgeDirection i j) x k + v k

theorem edgeOrthogonalHides_iff_edgeHides {K L : Set (ι → ℝ)} :
    EdgeOrthogonalHides K L ↔ EdgeHides K L := by
  exact ⟨fun h i j hij ↦ (orthogonalDirection_iff _ (edge_sum i j) (edge_ne hij)).mp (h i j hij),
    fun h i j hij ↦ (orthogonalDirection_iff _ (edge_sum i j) (edge_ne hij)).mpr (h i j hij)⟩

/-- Actual orthogonal shadow covering of every simplex edge direction is equivalent to
covering in all directions. -/
theorem edgeOrthogonalHides_iff [Nonempty ι] {K : Set (ι → ℝ)} (hcomp : IsCompact K)
    (hne : K.Nonempty) (hplane : K ⊆ Plane ι) :
    EdgeOrthogonalHides K (Simplex ι) ↔ OrthogonalHides K (Simplex ι) :=
  edgeOrthogonalHides_iff_edgeHides.trans
    ((edgeHides_iff_hides hcomp hne hplane).trans orthogonalHides_iff.symm)

#print axioms edgeOrthogonalHides_iff

theorem orthogonalHides_iff_translated_subset_body [Nonempty ι] {K : Set (ι → ℝ)} (hcomp : IsCompact K)
    (hne : K.Nonempty) (hplane : K ⊆ Plane ι) :
    OrthogonalHides K (Simplex ι) ↔ ∃ a : ℝ, 0 ≤ a ∧ ∃ c : ι → ℝ, (∑ i, c i) = 0 ∧
      ∀ x ∈ K, (fun i ↦ x i + c i) ∈ Body ι a :=
  orthogonalHides_iff.trans (hides_iff_translated_subset_body hcomp hne hplane)

#print axioms orthogonalHides_iff_translated_subset_body

end SimplexShadow
