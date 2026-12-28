module
public import problems.avkhadiev_hardy_problem8.lean.HardyIFS
public import problems.avkhadiev_hardy_problem8.lean.HardyPeriodicAttractor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric Topology Filter Bornology
open HardyObstacleDetour HardyPeriodicAttractor
namespace HardyIFSAttractor

abbrev Words (ι : Type*) (n : ℕ) := {w : List ι // w.length = n}

theorem finite_words (ι : Type*) [Finite ι] (n : ℕ) : Finite (Words ι n) := by
  apply Finite.of_injective (fun w : Words ι n => fun i : Fin n =>
    w.val.get (Fin.cast w.property.symm i))
  intro a b h
  apply Subtype.ext
  apply List.ext_get (a.property.trans b.property.symm)
  intro k ha hb
  have hk : k < n := by rwa [a.property] at ha
  have hh := congrFun h (⟨k,hk⟩ : Fin n)
  exact hh

def wordAffine {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V) : List ι → V ≃ᴬ[ℝ] V
  | [] => ContinuousAffineEquiv.refl ℝ V
  | i::w => (wordAffine S w).trans (S i)

theorem wordAffine_eq_wordMap {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V)
    (w : List ι) (x : V) :
    wordAffine S w x = HardyIFS.wordMap (fun i => S i) w x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [wordAffine, HardyIFS.wordMap, ih]

theorem prism_eq_affine_image {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V) (P : Set V)
    (w : List ι) : HardyIFS.prism (fun i => S i) P w = wordAffine S w '' P := by
  rw [HardyIFS.prism_eq_image]
  congr 1
  funext x
  exact (wordAffine_eq_wordMap S w x).symm

theorem wordAffine_dist_le {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V)
    {q : ℝ} (hq : 0 ≤ q) (hlip : ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y)
    (w : List ι) (x y : V) :
    dist (wordAffine S w x) (wordAffine S w y) ≤ q^w.length * dist x y := by
  induction w with
  | nil => simp [wordAffine]
  | cons i w ih =>
    simp only [wordAffine, ContinuousAffineEquiv.trans_apply, List.length_cons]
    calc
      _ ≤ q * dist (wordAffine S w x) (wordAffine S w y) := hlip i _ _
      _ ≤ q * (q^w.length * dist x y) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

/-- An affine word preserves strict inclusion in the interior of a larger root box. -/
theorem prism_interior_nested {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V)
    {P E : Set V} (hPE : P ⊆ interior E) (w : List ι) :
    HardyIFS.prism (fun i => S i) P w ⊆ interior (wordAffine S w '' E) := by
  rw [prism_eq_affine_image S]
  rw [← (show wordAffine S w '' interior E = interior (wordAffine S w '' E) from
    (wordAffine S w).toHomeomorph.image_interior E)]
  exact image_mono hPE

/-- Each fixed finite-word family of periodic expanded prisms is locally finite. -/
theorem periodic_word_locallyFinite {ι : Type*} [Finite ι]
    (S : ι → V ≃ᴬ[ℝ] V) {T : ℝ} (hT : 0 < T) (E : Set V)
    (hE : IsBounded E) (hmap : ∀ i, MapsTo (S i) E E) (n : ℕ) :
    LocallyFinite (fun k : Z × Words ι n =>
      translated T (wordAffine S k.2.val '' E) k.1) := by
  let _ : Finite (Words ι n) := finite_words ι n
  intro x
  obtain ⟨U,hU,hfin⟩ := locallyFinite_translated hT hE x
  refine ⟨U,hU,(hfin.prod (Set.finite_univ : (univ : Set (Words ι n)).Finite)).subset ?_⟩
  intro k hk
  refine ⟨?_,mem_univ _⟩
  have hsub : wordAffine S k.2.val '' E ⊆ E := by
    rw [← prism_eq_affine_image]
    exact HardyIFS.prism_subset_root (fun i => S i) E hmap k.2.val
  exact hk.mono (inter_subset_inter (image_mono hsub) Subset.rfl)

/-- Disjointness persists at every fixed level and across different periods. -/
theorem periodic_word_disjoint {ι : Type*}
    (S : ι → V ≃ᴬ[ℝ] V) {T : ℝ} (hT : 0 < T) (E : Set V)
    (hmap : ∀ i, MapsTo (S i) E E)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i '' E) (S j '' E))
    (hdiam : ∀ a ∈ E, ∀ b ∈ E, dist a b < T) (n : ℕ)
    (k l : Z × Words ι n) (hne : k ≠ l) :
    Disjoint (translated T (wordAffine S k.2.val '' E) k.1)
      (translated T (wordAffine S l.2.val '' E) l.1) := by
  by_cases hz : k.1 = l.1
  · have hw : k.2.val ≠ l.2.val := fun h =>
      hne (Prod.ext hz (Subtype.ext h))
    have hd := HardyIFS.prism_disjoint_same_length (fun i => S i) E hmap
      (fun i => (S i).injective) hdisj k.2.val l.2.val
      (k.2.property.trans l.2.property.symm) hw
    rw [prism_eq_affine_image S, prism_eq_affine_image S] at hd
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,he⟩ ⟨v,hv,he'⟩
    rw [← hz] at he'
    have hev : u = v := add_left_cancel (he.trans he'.symm)
    exact Set.disjoint_left.mp hd hu (hev.symm ▸ hv)
  · have hsub (w : List ι) : wordAffine S w '' E ⊆ E := by
      rw [← prism_eq_affine_image]
      exact HardyIFS.prism_subset_root (fun i => S i) E hmap w
    exact (translates_disjoint hT hdiam hz).mono (image_mono (hsub _)) (image_mono (hsub _))

def periodicAffine {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V) (T : ℝ) (n : ℕ)
    (k : Z × Words ι n) : V ≃ᴬ[ℝ] V :=
  (wordAffine S k.2.val).trans (ContinuousAffineEquiv.constVAdd ℝ V (center T k.1))

theorem periodicAffine_image {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V) (T : ℝ) (n : ℕ)
    (k : Z × Words ι n) (E : Set V) :
    periodicAffine S T n k '' E = translated T (wordAffine S k.2.val '' E) k.1 := by
  rw [translated, image_image]
  rfl

theorem periodicAffine_dist_le {ι : Type*} (S : ι → V ≃ᴬ[ℝ] V) (T : ℝ) (n : ℕ)
    {q : ℝ} (hq : 0 ≤ q) (hlip : ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y)
    (k : Z × Words ι n) (x y : V) :
    dist (periodicAffine S T n k x) (periodicAffine S T n k y) ≤ q^n * dist x y := by
  change dist (center T k.1 + wordAffine S k.2.val x)
    (center T k.1 + wordAffine S k.2.val y) ≤ _
  rw [dist_add_left]
  simpa only [k.2.property] using wordAffine_dist_le S hq hlip k.2.val x y

/-- Expanded-root-box criterion for a separated periodic affine IFS.
The expanded root box E strictly contains the compact root P; all expanded
first-level images are disjoint, stay in E, and shrink in the coordinate
sup metric. The conclusion constructs a proper connected domain, with
finite polygonal paths joining every pair of exterior points. -/
theorem periodic_ifs_domain {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : ι → V ≃ᴬ[ℝ] V) (P : Set V) (lo hi : V)
    {q T R : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hT : 0 < T) (hRT : 2*R < T)
    (hlip : ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y)
    (hlo : ∀ j, lo j ≤ hi j)
    (hP : IsCompact P) (hne : P.Nonempty)
    (hmapP : ∀ i, MapsTo (S i) P P)
    (hPE : P ⊆ interior (box lo hi))
    (hmapE : ∀ i, MapsTo (S i) (box lo hi) (box lo hi))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i '' box lo hi) (S j '' box lo hi))
    (hE : box lo hi ⊆ closedBall 0 R) :
    let F := HardyIFS.attractor (fun i => S i) P
    let C := periodic T F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧
      IsOpen Cᶜ ∧ IsPathConnected Cᶜ ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let F := HardyIFS.attractor (fun i => S i) P
  let C := periodic T F
  let E := box lo hi
  have hFc : IsCompact F := HardyIFS.attractor_compact (fun i => S i) P
    (fun i => (S i).continuous) hP
  have hFn : F.Nonempty := HardyIFS.attractor_nonempty (fun i => S i) P
    (fun i => (S i).continuous) hP hne hmapP
  have hC : IsClosed C := periodic_closed hT hFc
  have hgap : Cᶜ.Nonempty := periodic_gap hT hRT
    ((HardyIFS.attractor_subset_root (fun i => S i) P).trans (hPE.trans (interior_subset.trans hE)))
  have hEb : IsBounded E := isBounded_closedBall.subset hE
  have hED : ∀ a ∈ E, ∀ b ∈ E, dist a b ≤ 2*R := by
    intro a ha b hb
    have ha' := hE ha
    have hb' := hE hb
    calc
      dist a b ≤ dist a 0 + dist 0 b := dist_triangle _ _ _
      _ ≤ 2*R := by
        rw [dist_comm 0 b]
        have h1 : dist a 0 ≤ R := ha'
        have h2 : dist b 0 ≤ R := hb'
        linarith
  have hpoly : ∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y := by
    intro x hx y hy
    apply shrinking_cover_exterior_polygonal hC ?_ hx hy
    intro r hr
    have ht : Tendsto (fun n : ℕ => q^n * (2*R)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (2*R)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    let I := Z × Words ι n
    let K : I → Set V := fun k => periodicAffine S T n k '' E
    let v : I → V := fun k => periodicAffine S T n k lo
    refine ⟨I,K,v,?_,?_,?_,?_,?_,?_,?_⟩
    · convert periodic_word_locallyFinite S hT E hEb hmapE n using 1
      funext k
      exact periodicAffine_image S T n k E
    · intro k
      exact (periodicAffine S T n k).toHomeomorph.isClosedMap _ (box_closed _ _)
    · intro k l hkl
      change Disjoint (periodicAffine S T n k '' E) (periodicAffine S T n l '' E)
      rw [periodicAffine_image, periodicAffine_image]
      exact periodic_word_disjoint S hT E hmapE hdisj
        (fun a ha b hb => (hED a ha b hb).trans_lt hRT) n k l hkl
    · intro k
      change periodicAffine S T n k lo ∈ frontier (periodicAffine S T n k '' E)
      rw [← (show periodicAffine S T n k '' frontier E = frontier (periodicAffine S T n k '' E) from
        (periodicAffine S T n k).toHomeomorph.image_frontier E)]
      exact ⟨lo, mem_box_frontier.mpr ⟨mem_box.mpr (fun j => ⟨le_rfl,hlo j⟩),0,Or.inl rfl⟩,rfl⟩
    · intro k a ha b hb
      exact affine_box_frontier_polygonally_connected (periodicAffine S T n k) hlo a b ha hb
    · intro z hz
      obtain ⟨v0,f,hf,rfl⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw,hfw⟩ := (HardyIFS.mem_level_iff (fun i => S i) P n f).mp (mem_iInter.mp hf n)
      let k : I := (v0,⟨w,hw⟩)
      apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      change center T v0 + f ∈ interior (periodicAffine S T n k '' E)
      have hfi := prism_interior_nested S hPE w hfw
      rw [periodicAffine_image]
      change center T v0 + f ∈ interior ((ContinuousAffineEquiv.constVAdd ℝ V (center T v0)) '' (wordAffine S w '' E))
      rw [← (show (ContinuousAffineEquiv.constVAdd ℝ V (center T v0)) '' interior (wordAffine S w '' E) =
        interior ((ContinuousAffineEquiv.constVAdd ℝ V (center T v0)) '' (wordAffine S w '' E)) from
        (ContinuousAffineEquiv.constVAdd ℝ V (center T v0)).toHomeomorph.image_interior _)]
      exact ⟨f,hfi,rfl⟩
    · intro k z hz
      obtain ⟨a,ha,rfl⟩ := hz
      obtain ⟨f,hfp,hf⟩ := HardyIFS.every_prism_meets_attractor (fun i => S i) P hmapP hFn k.2.val
      rw [prism_eq_affine_image] at hfp
      obtain ⟨b,hb,rfl⟩ := hfp
      have hbE : b ∈ E := interior_subset (hPE hb)
      refine ⟨periodicAffine S T n k b,?_,?_⟩
      · exact mem_iUnion.mpr ⟨k.1, ⟨wordAffine S k.2.val b,hf,rfl⟩⟩
      · exact ((periodicAffine_dist_le S T n hq hlip k a b).trans
          (mul_le_mul_of_nonneg_left (hED a ha b hbE) (pow_nonneg hq _))).trans hn.le
  exact ⟨hFc,hFn,hC,periodic_nonempty hFn,hC.isOpen_compl,
    isPathConnected_iff.mpr ⟨hgap,fun x hx y hy => (hpoly x hx y hy).joinedIn⟩,hpoly⟩

/-- Expand a coordinate box by delta in every coordinate. -/
def expandLo (lo : V) (δ : ℝ) : V := fun j => lo j - δ
def expandHi (hi : V) (δ : ℝ) : V := fun j => hi j + δ

theorem box_expanded_interior {lo hi : V} {δ : ℝ} (hδ : 0 < δ) :
    box lo hi ⊆ interior (box (expandLo lo δ) (expandHi hi δ)) := by
  intro x hx
  rw [box_interior]
  apply Set.mem_pi.mpr
  intro j _
  obtain ⟨hl,hh⟩ := mem_box.mp hx j
  change lo j - δ < x j ∧ x j < hi j + δ
  constructor <;> linarith

/-- Coordinate projection onto P witnesses exact sup-norm clearance <=delta
from any point of an expanded rectangular box. -/
theorem expanded_box_near {lo hi : V} (hlo : ∀ j, lo j ≤ hi j)
    {δ : ℝ} (hδ : 0 ≤ δ) {x : V} (hx : x ∈ box (expandLo lo δ) (expandHi hi δ)) :
    ∃ a ∈ box lo hi, dist x a ≤ δ := by
  let a : V := fun j => max (lo j) (min (hi j) (x j))
  refine ⟨a,mem_box.mpr (fun j => ⟨le_max_left _ _, max_le (hlo j) (min_le_left _ _)⟩),?_⟩
  apply (dist_pi_le_iff hδ).mpr
  intro j
  obtain ⟨hl,hh⟩ := mem_box.mp hx j
  change lo j - δ ≤ x j at hl
  change x j ≤ hi j + δ at hh
  rw [Real.dist_eq]
  change |x j - max (lo j) (min (hi j) (x j))| ≤ δ
  rw [abs_le]
  by_cases h : x j < lo j
  · rw [min_eq_right (h.le.trans (hlo j)), max_eq_left h.le]
    constructor <;> linarith
  · have h' : lo j ≤ x j := le_of_not_gt h
    rw [max_eq_right (le_min (hlo j) h')]
    by_cases h2 : hi j ≤ x j
    · rw [min_eq_left h2]; constructor <;> linarith
    · rw [min_eq_right (le_of_not_ge h2)]; constructor <;> linarith

theorem near_box_in_expanded {lo hi x a : V} {δ : ℝ}
    (ha : a ∈ box lo hi) (hd : dist x a ≤ δ) :
    x ∈ box (expandLo lo δ) (expandHi hi δ) := by
  apply mem_box.mpr
  intro j
  have hj := (dist_le_pi_dist x a j).trans hd
  rw [Real.dist_eq, abs_le] at hj
  obtain ⟨hl,hh⟩ := mem_box.mp ha j
  change lo j - δ ≤ x j ∧ x j ≤ hi j + δ
  constructor <;> linarith

/-- A contracting affine map carrying P into P carries every coordinate
expansion of P into itself; all positive-distance separated children
remain disjoint for sufficiently small prescribed expansion. -/
theorem expanded_box_maps_disjoint {ι : Type*}
    (S : ι → V ≃ᴬ[ℝ] V) (lo hi : V) {q δ g : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hgap : 2*q*δ < g) (hlo : ∀ j, lo j ≤ hi j)
    (hlip : ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y)
    (hmap : ∀ i, MapsTo (S i) (box lo hi) (box lo hi))
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ box lo hi, ∀ b ∈ box lo hi,
      g ≤ dist (S i a) (S j b)) :
    let E := box (expandLo lo δ) (expandHi hi δ)
    (∀ i, MapsTo (S i) E E) ∧ (∀ i j, i ≠ j → Disjoint (S i '' E) (S j '' E)) := by
  let E := box (expandLo lo δ) (expandHi hi δ)
  constructor
  · intro i x hx
    obtain ⟨a,ha,hd⟩ := expanded_box_near hlo hδ hx
    apply near_box_in_expanded (hmap i ha)
    calc
      _ ≤ q * dist x a := hlip i _ _
      _ ≤ q * δ := mul_le_mul_of_nonneg_left hd hq
      _ ≤ δ := by nlinarith
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,he⟩ ⟨y,hy,he'⟩
    obtain ⟨a,ha,hxa⟩ := expanded_box_near hlo hδ hx
    obtain ⟨b,hb,hyb⟩ := expanded_box_near hlo hδ hy
    have h1 : dist (S i a) z ≤ q * δ := by
      rw [← he, dist_comm]
      exact (hlip i _ _).trans (mul_le_mul_of_nonneg_left hxa hq)
    have h2 : dist z (S j b) ≤ q * δ := by
      rw [← he']
      exact (hlip j _ _).trans (mul_le_mul_of_nonneg_left hyb hq)
    exact (not_le_of_gt hgap) ((hsep i j hij a ha b hb).trans
      ((dist_triangle _ z _).trans (by linarith)))

/-- Fully explicit geometric criterion: the original box is carried into
itself by the affine contractions, first-level images have a uniform
strict gap, and the period exceeds twice the radius of the root box.
No enlarged-cover assumptions are needed. -/
theorem periodic_box_ifs_domain {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : ι → V ≃ᴬ[ℝ] V) (lo hi : V) {q T R g : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T) (hRT : 2*R < T) (hg : 0 < g)
    (hlo : ∀ j, lo j ≤ hi j)
    (hlip : ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y)
    (hmap : ∀ i, MapsTo (S i) (box lo hi) (box lo hi))
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ box lo hi, ∀ b ∈ box lo hi,
      g ≤ dist (S i a) (S j b))
    (hP : box lo hi ⊆ closedBall 0 R) :
    let F := HardyIFS.attractor (fun i => S i) (box lo hi)
    let C := periodic T F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧
      IsOpen Cᶜ ∧ IsPathConnected Cᶜ ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let δ := min (g/4) ((T-2*R)/4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hdg : δ ≤ g/4 := min_le_left _ _
  have hdt : δ ≤ (T-2*R)/4 := min_le_right _ _
  have hgap : 2*q*δ < g := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) hδ.le]
  have hRT' : 2*(R+δ) < T := by linarith
  have helo : ∀ j, expandLo lo δ j ≤ expandHi hi δ j := by
    intro j
    change lo j - δ ≤ hi j + δ
    linarith [hlo j]
  obtain ⟨hm,hd⟩ := expanded_box_maps_disjoint S lo hi hq hq1.le hδ.le hgap hlo hlip hmap hsep
  have hE : box (expandLo lo δ) (expandHi hi δ) ⊆ closedBall 0 (R+δ) := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := expanded_box_near hlo hδ.le hx
    have ha' : dist a 0 ≤ R := hP ha
    exact (dist_triangle x a 0).trans (by linarith)
  exact periodic_ifs_domain S (box lo hi) (expandLo lo δ) (expandHi hi δ)
    hq hq1 hT hRT' hlip helo (isCompact_univ_pi (fun _ => isCompact_Icc))
    ⟨lo,mem_box.mpr (fun j => ⟨le_rfl,hlo j⟩)⟩ hmap
    (box_expanded_interior hδ) hm hd hE

/-- Euclidean distance of the three coordinate vectors, expressed directly
in terms of their coordinates. The ambient Lean V uses the sup metric for topology. -/
noncomputable def euclideanDist (x y : V) : ℝ :=
  Real.sqrt (∑ j : Fin 3, (x j - y j)^2)

theorem euclideanDist_sup_comparison (x y : V) :
    dist x y ≤ euclideanDist x y ∧ euclideanDist x y ≤ 2*dist x y := by
  let A := ∑ j : Fin 3, (x j - y j)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (euclideanDist x y)^2 = A := Real.sq_sqrt hA
  have hn : 0 ≤ euclideanDist x y := Real.sqrt_nonneg _
  have hcoord (j : Fin 3) : |x j - y j| ≤ euclideanDist x y := by
    have hle : (x j - y j)^2 ≤ A :=
      Finset.single_le_sum (f := fun i : Fin 3 => (x i - y i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith [sq_abs (x j - y j), abs_nonneg (x j - y j)]
  have hup : A ≤ 3 * dist x y ^ 2 := by
    calc
      A ≤ ∑ j : Fin 3, dist x y ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hh := dist_le_pi_dist x y j
        rw [Real.dist_eq] at hh
        nlinarith [sq_abs (x j-y j), abs_nonneg (x j-y j), dist_nonneg (x := x) (y := y)]
      _ = _ := by simp
  constructor
  · apply (dist_pi_le_iff hn).mpr
    intro j
    rw [Real.dist_eq]
    exact hcoord j
  · nlinarith [dist_nonneg (x := x) (y := y)]

/-- A Euclidean common-ratio affine similarity IFS with lambda<1/2 satisfies
the sup metric contraction criterion with q=2 lambda. The original positive
Euclidean separation becomes at least half the separation in the sup metric. -/
theorem periodic_euclidean_similarity_domain {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : ι → V ≃ᴬ[ℝ] V) (lo hi : V) {a T R g : ℝ}
    (ha : 0 < a) (ha1 : a < 1/2) (hT : 0 < T) (hRT : 2*R < T) (hg : 0 < g)
    (hlo : ∀ j, lo j ≤ hi j)
    (hs : ∀ i x y, euclideanDist (S i x) (S i y) = a * euclideanDist x y)
    (hmap : ∀ i, MapsTo (S i) (box lo hi) (box lo hi))
    (hsep : ∀ i j, i ≠ j → ∀ u ∈ box lo hi, ∀ v ∈ box lo hi,
      g ≤ euclideanDist (S i u) (S j v))
    (hP : box lo hi ⊆ closedBall 0 R) :
    let F := HardyIFS.attractor (fun i => S i) (box lo hi)
    let C := periodic T F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧
      IsOpen Cᶜ ∧ IsPathConnected Cᶜ ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  apply periodic_box_ifs_domain S lo hi (q := 2*a) (T := T) (R := R) (g := g/2)
    (by positivity) (by linarith) hT hRT (half_pos hg) hlo ?_ hmap ?_ hP
  · intro i x y
    calc
      _ ≤ euclideanDist (S i x) (S i y) := (euclideanDist_sup_comparison _ _).1
      _ = a * euclideanDist x y := hs i x y
      _ ≤ a * (2 * dist x y) :=
        mul_le_mul_of_nonneg_left (euclideanDist_sup_comparison x y).2 ha.le
      _ = _ := by ring
  · intro i j hij u hu v hv
    have hh := (hsep i j hij u hu v hv).trans (euclideanDist_sup_comparison (S i u) (S j v)).2
    linarith

/-- Euclidean metric crosswalk to the actual mathlib Euclidean space. -/
theorem euclideanDist_eq_PiL2 (x y : V) :
    euclideanDist x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) := by
  rw [PiLp.dist_eq_of_L2]
  unfold euclideanDist
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.dist_eq]
  exact (sq_abs _).symm

/-- Rational orthogonal frame on a coordinate space, in exact Householder form. -/
def dot3 (x y : V) : ℝ := x 0*y 0 + x 1*y 1 + x 2*y 2

noncomputable def frameCoeff (v x : V) : ℝ := 2*dot3 v x / dot3 v v
noncomputable def frame (v x : V) : V := frameCoeff v x • v - x

theorem frameCoeff_mul {v x : V} (hv : dot3 v v ≠ 0) :
    frameCoeff v x * dot3 v v = 2*dot3 v x := by
  rw [frameCoeff]
  field_simp

theorem dot_frame {v x : V} (hv : dot3 v v ≠ 0) : dot3 v (frame v x) = dot3 v x := by
  have he := frameCoeff_mul (x := x) hv
  unfold dot3 at he ⊢
  simp only [frame, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [he]

theorem frame_involutive {v : V} (hv : dot3 v v ≠ 0) : Function.Involutive (frame v) := by
  intro x
  have hc : frameCoeff v (frame v x) = frameCoeff v x := by rw [frameCoeff, dot_frame hv, ← frameCoeff]
  funext j
  change frameCoeff v (frame v x) * v j - (frameCoeff v x * v j - x j) = x j
  rw [hc]
  ring

theorem frame_preserves_dot_self {v x : V} (hv : dot3 v v ≠ 0) :
    dot3 (frame v x) (frame v x) = dot3 x x := by
  let c := frameCoeff v x
  have he : c * dot3 v v = 2*dot3 v x := frameCoeff_mul hv
  have hex : c^2 * dot3 v v - 2*c*dot3 v x = 0 := by
    calc
      _ = c * (c*dot3 v v - 2*dot3 v x) := by ring
      _ = 0 := by rw [he]; ring
  calc
    _ = dot3 x x + (c^2 * dot3 v v - 2*c*dot3 v x) := by
      unfold dot3
      change ((c*v 0-x 0)*(c*v 0-x 0) + (c*v 1-x 1)*(c*v 1-x 1) +
        (c*v 2-x 2)*(c*v 2-x 2)) = _
      ring
    _ = _ := by rw [hex, add_zero]

noncomputable def frameLinear (v : V) : V →ₗ[ℝ] V where
  toFun := frame v
  map_add' x y := by
    have hc : frameCoeff v (x+y) = frameCoeff v x + frameCoeff v y := by
      simp only [frameCoeff,dot3,Pi.add_apply, ← add_div]
      ring
    funext j
    change frameCoeff v (x+y)*v j-(x j+y j) =
      (frameCoeff v x*v j-x j)+(frameCoeff v y*v j-y j)
    rw [hc]
    ring
  map_smul' a x := by
    have hc : frameCoeff v (a • x) = a * frameCoeff v x := by
      simp only [frameCoeff,dot3,Pi.smul_apply,smul_eq_mul]
      ring
    funext j
    change frameCoeff v (a • x)*v j - a*x j = a*(frameCoeff v x*v j-x j)
    rw [hc]
    ring

noncomputable def frameLinearEquiv (v : V) (hv : dot3 v v ≠ 0) : V ≃ₗ[ℝ] V :=
  LinearEquiv.mk (frameLinear v) (frame v) (frame_involutive hv) (frame_involutive hv)

theorem frame_preserves_euclideanDist {v : V} (hv : dot3 v v ≠ 0) (x y : V) :
    euclideanDist (frame v x) (frame v y) = euclideanDist x y := by
  have hsub : frame v x - frame v y = frame v (x-y) :=
    ((frameLinear v).map_sub x y).symm
  have hdot := frame_preserves_dot_self (x := x-y) hv
  have hsum : ∑ j : Fin 3, (frame v x j-frame v y j)^2 = dot3 (frame v x-frame v y) (frame v x-frame v y) := by
    rw [Fin.sum_univ_three]
    unfold dot3
    simp only [Pi.sub_apply]
    ring
  unfold euclideanDist
  rw [hsum,hsub,hdot]
  congr 1
  rw [Fin.sum_univ_three]
  unfold dot3
  simp only [Pi.sub_apply]
  ring

def e3 : V := ![0,0,1]

theorem inward_frame_nonzero {m : V} (hm : 0 < m 2) : dot3 (m+e3) (m+e3) ≠ 0 := by
  change (m 0+0)*(m 0+0)+(m 1+0)*(m 1+0)+(m 2+1)*(m 2+1) ≠ 0
  intro h
  nlinarith [sq_nonneg (m 0),sq_nonneg (m 1),sq_nonneg (m 2)]

/-- Frame third column is exactly the inward unit normal m; denominators
are nonzero on the cap m_z >=3/5. Formula uses rational operations only. -/
theorem frame_e3 {m : V} (hm : dot3 m m = 1) (hmz : 0 < m 2) :
    frame (m+e3) e3 = m := by
  have hv : dot3 (m+e3) (m+e3) ≠ 0 := inward_frame_nonzero hmz
  have h1 : dot3 (m+e3) (m+e3) = 2 * dot3 (m+e3) e3 := by
    unfold dot3 at hm
    change (m 0+0)*(m 0+0)+(m 1+0)*(m 1+0)+(m 2+1)*(m 2+1) =
      2*((m 0+0)*0+(m 1+0)*0+(m 2+1)*1)
    nlinarith [hm]
  have hc : frameCoeff (m+e3) e3 = 1 := by
    rw [frameCoeff, ← h1, div_self hv]
  rw [frame, hc, one_smul, add_sub_cancel_right]

/-- Exactly the rational-scale and rational-frame affine map used by each
retained tangent-lattice center. No metric similarity is assumed. -/
noncomputable def templateAffine (a : ℝ) (ha : 0 < a) (m : V) (hmz : 0 < m 2) (Y : V) :
    V ≃ᴬ[ℝ] V :=
  (((frameLinearEquiv (m+e3) (inward_frame_nonzero hmz)).toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := V) (Units.mk0 a ha.ne'))).toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ V Y)

theorem templateAffine_apply (a : ℝ) (ha : 0 < a) (m : V) (hmz : 0 < m 2) (Y x : V) :
    templateAffine a ha m hmz Y x = Y + a • frame (m+e3) x := rfl

theorem templateAffine_similarity (a : ℝ) (ha : 0 < a) (m : V) (hmz : 0 < m 2) (Y x y : V) :
    euclideanDist (templateAffine a ha m hmz Y x) (templateAffine a ha m hmz Y y) =
      a * euclideanDist x y := by
  rw [templateAffine_apply,templateAffine_apply,← frame_preserves_euclideanDist (inward_frame_nonzero hmz) x y]
  unfold euclideanDist
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he : (∑ j : Fin 3, ((Y j+a*frame (m+e3) x j)-(Y j+a*frame (m+e3) y j))^2) =
      a^2 * ∑ j : Fin 3, (frame (m+e3) x j-frame (m+e3) y j)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

def rootLo : V := ![-1,-1,-1]
def rootHi : V := ![1,1,0]

/-- Concrete numerical-scale bridge: the rational-template finite set of
retained facet sites with inward unit normal and specified first-level
containment and gap produces the actual periodic proper connected domain.
Only the geometric certification of the retained sites is external. -/
theorem effective_template_domain {ι : Type*} [Fintype ι] [Nonempty ι]
    (m Y : ι → V) (hmz : ∀ i, 0 < m i 2)
    (hmap : ∀ i, MapsTo (templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity) (m i) (hmz i) (Y i))
      (box rootLo rootHi) (box rootLo rootHi))
    (hsep : ∀ i j, i ≠ j → ∀ u ∈ box rootLo rootHi, ∀ v ∈ box rootLo rootHi,
      (2:ℝ)^(-275:ℤ) ≤ euclideanDist
        (templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity) (m i) (hmz i) (Y i) u)
        (templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity) (m j) (hmz j) (Y j) v)) :
    let S := fun i => templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity) (m i) (hmz i) (Y i)
    let F := HardyIFS.attractor (fun i => S i) (box rootLo rootHi)
    let C := periodic (2^20) F
    IsCompact F ∧ F.Nonempty ∧ IsClosed C ∧ C.Nonempty ∧
      IsOpen Cᶜ ∧ IsPathConnected Cᶜ ∧
      (∀ x ∈ Cᶜ, ∀ y ∈ Cᶜ, PolyJoined Cᶜ x y) := by
  let S := fun i => templateAffine ((2:ℝ)^(-256:ℤ)) (by positivity) (m i) (hmz i) (Y i)
  apply periodic_euclidean_similarity_domain S rootLo rootHi (a := (2:ℝ)^(-256:ℤ))
    (T := 2^20) (R := 1) (g := (2:ℝ)^(-275:ℤ))
    (by positivity) (by norm_num) (by positivity) (by norm_num) (by positivity)
    ?_ ?_ hmap hsep ?_
  · intro j
    fin_cases j <;> norm_num [rootLo, rootHi]
  · intro i x y
    exact templateAffine_similarity _ _ _ _ _ _ _
  · intro x hx
    apply (show dist x 0 ≤ 1 from ?_)
    apply (dist_pi_le_iff zero_le_one).mpr
    intro j
    have hj := mem_box.mp hx j
    rw [Real.dist_eq]
    change |x j - 0| ≤ 1
    rw [sub_zero,abs_le]
    fin_cases j <;> norm_num [rootLo,rootHi] at hj ⊢ <;> rcases hj with ⟨hl,hh⟩ <;> constructor <;> linarith

#print axioms euclideanDist_eq_PiL2
#print axioms frameCoeff_mul
#print axioms dot_frame
#print axioms frame_involutive
#print axioms frame_preserves_dot_self
#print axioms frame_preserves_euclideanDist
#print axioms inward_frame_nonzero
#print axioms frame_e3
#print axioms templateAffine_apply
#print axioms templateAffine_similarity
#print axioms effective_template_domain
#print axioms euclideanDist_sup_comparison
#print axioms periodic_euclidean_similarity_domain
#print axioms box_expanded_interior
#print axioms expanded_box_near
#print axioms near_box_in_expanded
#print axioms expanded_box_maps_disjoint
#print axioms periodic_box_ifs_domain
#print axioms finite_words
#print axioms wordAffine_eq_wordMap
#print axioms prism_eq_affine_image
#print axioms wordAffine_dist_le
#print axioms prism_interior_nested
#print axioms periodic_word_locallyFinite
#print axioms periodic_word_disjoint
#print axioms periodicAffine_image
#print axioms periodicAffine_dist_le
#print axioms periodic_ifs_domain
end HardyIFSAttractor

end AvkhadievHardyProblem8
