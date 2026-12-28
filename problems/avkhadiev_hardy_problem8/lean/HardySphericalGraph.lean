module
public import problems.avkhadiev_hardy_problem8.lean.HardySphereNormals
public import problems.avkhadiev_hardy_problem8.lean.HardyDiskArea
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8
open scoped BigOperators
open Real Set
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
namespace HardySphericalGraph
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def dot3 (u n : Space) : ℝ := ∑ i, u i*n i

def vec (x : Plane) (z : ℝ) : Space := WithLp.toLp 2 ![x 0,x 1,z]

theorem dot_unit_bounds (u n : Space) (hu : ‖u‖=1) (hn : ‖n‖=1) :
    dot3 u n ≤ 1 ∧ ‖u-n‖^2 = 2-2*dot3 u n := by
  have hu' : (u 0)^2+(u 1)^2+(u 2)^2=1 := by
    have h : ‖u‖^2=1 := by rw [hu]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  have hn' : (n 0)^2+(n 1)^2+(n 2)^2=1 := by
    have h : ‖n‖^2=1 := by rw [hn]; norm_num
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at h
  have h : ‖u-n‖^2=2-2*dot3 u n := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,dot3,Fin.sum_univ_three]
    change (u 0-n 0)^2+(u 1-n 1)^2+(u 2-n 2)^2=_
    nlinarith
  exact ⟨by nlinarith [sq_nonneg ‖u-n‖],h⟩

theorem norm_vec_sq (x : Plane) (z : ℝ) : ‖vec x z‖^2 = ‖x‖^2+z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

/-- The actual finite dyadic index set is specified by a predicate, never
enumerated or reduced in the kernel. -/
def gridSet : Set (ℤ × ℤ) := {t |
  |t.1|≤2^25 ∧ |t.2|≤2^25 ∧
  ((t.1:ℝ)*(2:ℝ)^(-26:ℤ))^2+((t.2:ℝ)*(2:ℝ)^(-26:ℤ))^2≤1/4}

theorem gridSet_finite : gridSet.Finite := by
  refine ((Set.finite_Icc (a := -(2^25:ℤ)) (b := 2^25)).prod
    (Set.finite_Icc (a := -(2^25:ℤ)) (b := 2^25))).subset ?_
  intro t ht
  exact ⟨abs_le.mp ht.1,abs_le.mp ht.2.1⟩

@[irreducible] def indexGrid : Finset (ℤ × ℤ) := gridSet_finite.toFinset

theorem mem_indexGrid (i j : ℤ) :
    (i,j)∈indexGrid ↔ |i|≤2^25 ∧ |j|≤2^25 ∧
      ((i:ℝ)*(2:ℝ)^(-26:ℤ))^2+((j:ℝ)*(2:ℝ)^(-26:ℤ))^2≤1/4 := by
  unfold indexGrid
  rw [Set.Finite.mem_toFinset]
  rfl

def gridNormal (t : ℤ × ℤ) : Space :=
  HardySphereNormals.normal ((t.1:ℝ)*(2:ℝ)^(-26:ℤ)) ((t.2:ℝ)*(2:ℝ)^(-26:ℤ))

@[irreducible] def normals : Finset Space := indexGrid.image gridNormal

theorem indexGrid_nonempty : indexGrid.Nonempty := by
  refine ⟨(0,0),?_⟩
  rw [mem_indexGrid]
  norm_num

theorem normals_nonempty : normals.Nonempty := by
  unfold normals
  exact indexGrid_nonempty.image _

theorem normals_unit_down (n : Space) (hn : n∈normals) : ‖n‖=1 ∧ n 2≤ -(3/5) := by
  rw [normals,Finset.mem_image] at hn
  obtain ⟨t,ht,rfl⟩ := hn
  have ht' := ((mem_indexGrid t.1 t.2).mp ht).2.2
  exact ⟨HardySphereNormals.normal_unit _ _,
    HardySphereNormals.normal_downward _ _ ht'⟩

theorem normals_net (u : Space) (hu : ‖u‖=1) (hq : u 2≤ -(3/5)) :
    ∃ n∈normals, ‖n-u‖≤(2:ℝ)^(-22:ℤ) := by
  obtain ⟨i,j,hi,hj,hij,hnet⟩ := HardySphereNormals.euclidean_cap_net u hu hq
  have hmem : (i,j)∈indexGrid := (mem_indexGrid i j).mpr ⟨hi,hj,hij⟩
  refine ⟨gridNormal (i,j),?_,hnet⟩
  unfold normals
  exact Finset.mem_image_of_mem _ hmem

/-- The unclipped supporting plane heights, each with a strictly downward normal. -/
def planeHeight (x : Plane) (n : Space) : ℝ :=
  3/5+(n 0*x 0+n 1*x 1-1)/(-n 2)

def maxHeight (N : Finset Space) (hN : N.Nonempty) (x : Plane) : ℝ :=
  (N.image (planeHeight x)).max' (hN.image _)

theorem maxHeight_attained (N : Finset Space) (hN : N.Nonempty) (x : Plane) :
    ∃ n∈N, planeHeight x n=maxHeight N hN x := by
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem planeHeight_le_max (N : Finset Space) (hN : N.Nonempty) (x : Plane) (n : Space) (hn : n∈N) :
    planeHeight x n≤maxHeight N hN x :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ hn)

def q0 (x : Plane) : ℝ := Real.sqrt (1-‖x‖^2)

theorem sphere_graph_lower (N : Finset Space)
    (hunit : ∀ n∈N, ‖n‖=1 ∧ n 2≤ -(3/5)) (x : Plane) (hx : ‖x‖≤4/5) (n : Space) (hn : n∈N) :
    planeHeight x n≤3/5-q0 x := by
  obtain ⟨hnu,hnd⟩ := hunit n hn
  have hq : 0≤1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have hsq : q0 x ^ 2=1-‖x‖^2 := Real.sq_sqrt hq
  have hunit : ‖vec x (-q0 x)‖=1 := by
    have hs := norm_vec_sq x (-q0 x)
    nlinarith [norm_nonneg (vec x (-q0 x))]
  have hd := (dot_unit_bounds (vec x (-q0 x)) n hunit hnu).1
  unfold dot3 at hd
  rw [Fin.sum_univ_three] at hd
  change x 0*n 0+x 1*n 1+(-q0 x)*n 2≤1 at hd
  unfold planeHeight
  have hnp : 0 < -n 2 := by linarith
  have h : (n 0*x 0+n 1*x 1-1)/(-n 2)≤ -q0 x := (div_le_iff₀ hnp).2 (by nlinarith)
  linarith only [h]

theorem maxHeight_below_sphere (N : Finset Space) (hN : N.Nonempty)
    (hunit : ∀ n∈N, ‖n‖=1 ∧ n 2≤ -(3/5)) (x : Plane) (hx : ‖x‖≤4/5) :
    maxHeight N hN x≤3/5-q0 x := by
  obtain ⟨n,hn,heq⟩ := maxHeight_attained N hN x
  rw [← heq]
  exact sphere_graph_lower N hunit x hx n hn

/-- On the footprint disk, the graph's actual selected plane is below the sphere
and has a nearly spherical normal, with bounded tangential displacement. -/
theorem active_graph_cap (N : Finset Space) (hN : N.Nonempty)
    (hunit : ∀ n∈N, ‖n‖=1 ∧ n 2≤ -(3/5))
    (hnetFamily : ∀ u : Space, ‖u‖=1 → u 2≤ -(3/5) → ∃ n∈N, ‖n-u‖≤(2:ℝ)^(-22:ℤ))
    (x : Plane) (hx : ‖x‖≤4/5)
    (n : Space) (hn : n∈N) (hactive : planeHeight x n = maxHeight N hN x) :
    let s := 3/5-maxHeight N hN x
    let V := vec x (-s)
    let _r := ‖V‖
    let η := (2:ℝ)^(-22:ℤ)
    maxHeight N hN x ≤ 0 ∧
    ‖V-n‖≤2*η ∧
    -n 2≤q0 x+4*η ∧
    1/q0 x-12*η≤1/(-n 2) := by
  dsimp only
  let s := 3/5-maxHeight N hN x
  let V := vec x (-s)
  let r := ‖V‖
  let η := (2:ℝ)^(-22:ℤ)
  obtain ⟨hnu,hnd⟩ := hunit n hn
  have hs : q0 x≤s := by dsimp [s]; linarith [maxHeight_below_sphere N hN hunit x hx]
  have hq0sq : q0 x^2=1-‖x‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg x])
  have hq0 : 3/5≤q0 x := by
    have hpos : 0≤q0 x := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (by norm_num : 0≤(3/5:ℝ)) hpos).mp
    have hb := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith only [hq0sq,hb]
  have hspos : 0<s := by linarith
  have hrsq : r^2=‖x‖^2+s^2 := by
    have hh := norm_vec_sq x (-s)
    dsimp [r,V]
    nlinarith
  have hrmin : 1≤r := by
    have hh := pow_le_pow_left₀ (show 0≤q0 x by linarith) hs 2
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by nlinarith)
  have hrpos : 0<r := by linarith
  let u := r⁻¹ • V
  have hu : ‖u‖=1 := by
    rw [show u=r⁻¹ • V from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hrpos)]
    change r⁻¹*r=1
    exact inv_mul_cancel₀ hrpos.ne'
  have hu2 : u 2= -s/r := by
    change r⁻¹*(-s) = _
    ring
  have hqbr : 3/5≤s/r := by
    apply (sq_le_sq₀ (by norm_num : 0≤(3/5:ℝ)) (by positivity : 0≤s/r)).mp
    rw [show (s/r)^2=s^2/r^2 from div_pow s r 2]
    apply (le_div_iff₀ (sq_pos_of_pos hrpos)).2
    have hρ : ‖x‖^2≤(4/5:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hs' : (3/5:ℝ)^2≤s^2 := pow_le_pow_left₀ (by norm_num) (hq0.trans hs) 2
    nlinarith
  have hucap : u 2≤ -(3/5) := by rw [hu2,neg_div]; exact neg_le_neg hqbr
  obtain ⟨m,hm,hnet⟩ := hnetFamily u hu hucap
  have hmu := (hunit m hm).1
  have hclose : ‖u-m‖^2≤η^2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hnet 2
  have hdotm := (dot_unit_bounds u m hu hmu).2
  have hdotlower : 1-η^2/2≤dot3 u m := by
    rw [hdotm] at hclose
    rw [show 1-η^2/2=(2-η^2)/2 by ring]
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).2
    linarith only [hclose]
  have hscale : r • u=V := by
    dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hrpos.ne',one_smul]
  have hunitplane (k : Space) (hk : k∈N) : dot3 V k≤1 := by
    have hkdown := (hunit k hk).2
    have hh := planeHeight_le_max N hN x k hk
    unfold planeHeight at hh
    have hh' : (k 0*x 0+k 1*x 1-1)/(-k 2)≤ -s := by dsimp [s]; linarith
    have hh'' := (div_le_iff₀ (show 0 < -k 2 by linarith)).mp hh'
    unfold dot3
    rw [Fin.sum_univ_three]
    change x 0*k 0+x 1*k 1+(-s)*k 2≤1
    nlinarith
  have hnplane : dot3 V n=1 := by
    unfold planeHeight at hactive
    have hh : (n 0*x 0+n 1*x 1-1)/(-n 2)= -s := by dsimp [s]; linarith
    have hh' := (div_eq_iff (show -n 2≠0 by linarith)).mp hh
    unfold dot3
    rw [Fin.sum_univ_three]
    change x 0*n 0+x 1*n 1+(-s)*n 2=1
    nlinarith
  have hdotscale (k : Space) : dot3 V k=r*dot3 u k := by
    rw [← hscale,dot3,dot3,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (r*u i)*k i=r*(u i*k i)
    ring
  have hdn : r*dot3 u n=1 := by rw [← hdotscale,hnplane]
  have hdm : r*dot3 u m≤1 := by rw [← hdotscale]; exact hunitplane m hm
  have hcmp : dot3 u m≤dot3 u n := by
    exact le_of_mul_le_mul_left (by linarith) hrpos
  have hlower : 1-η^2/2≤dot3 u n := hdotlower.trans hcmp
  have hupper := (dot_unit_bounds u n hu hnu).1
  obtain ⟨_,hrmax,hrsq'⟩ := HardySphereNormals.radial_bounds η (dot3 u n) r
    (by positivity) (by norm_num [η]) hlower hupper hdn
  have htangent : ‖V-n‖≤2*η := by
    rw [← hscale]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [HardySphereNormals.tangent_displacement u n r hu hnu hdn]
    exact hrsq'
  have hclose' : ‖u-n‖≤η := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [(dot_unit_bounds u n hu hnu).2]
    linarith
  have hcoord : |u 2-n 2|≤η := by
    calc
      _ = ‖(u-n) 2‖ := by rfl
      _ ≤ ‖u-n‖ := PiLp.norm_apply_le (u-n) 2
      _ ≤ η := hclose'
  have hqn : -n 2 ≤ s/r+η := by
    have hh := (abs_le.mp hcoord).2
    rw [hu2,neg_div] at hh
    linarith only [hh]
  have hqeq : (s/r)^2=1-‖x‖^2/r^2 := by
    field_simp [hrpos.ne']
    linarith
  have hfactor := HardyDiskArea.area_factor_bound ‖x‖ r (s/r) (q0 x) (-n 2) η
     rfl (norm_nonneg x) hx hrmin hrmax hqbr hqeq hq0 hq0sq (by linarith) hqn
  exact ⟨by dsimp [s] at hs; linarith,htangent,hfactor⟩

/-- Actual dyadic finite normal family satisfies the exact cap result. -/
theorem dyadic_active_graph_cap (x : Plane) (hx : ‖x‖≤4/5)
    (n : Space) (hn : n∈normals) (hactive : planeHeight x n=maxHeight normals normals_nonempty x) :
    let s := 3/5-maxHeight normals normals_nonempty x
    let V := vec x (-s)
    let η := (2:ℝ)^(-22:ℤ)
    maxHeight normals normals_nonempty x≤0 ∧ ‖V-n‖≤2*η ∧
    -n 2≤q0 x+4*η ∧ 1/q0 x-12*η≤1/(-n 2) :=
  active_graph_cap normals normals_nonempty normals_unit_down normals_net x hx n hn hactive

end
end HardySphericalGraph

#print axioms HardySphericalGraph.dot_unit_bounds
#print axioms HardySphericalGraph.norm_vec_sq
#print axioms HardySphericalGraph.indexGrid_nonempty
#print axioms HardySphericalGraph.normals_nonempty
#print axioms HardySphericalGraph.normals_unit_down
#print axioms HardySphericalGraph.normals_net
#print axioms HardySphericalGraph.maxHeight_attained
#print axioms HardySphericalGraph.planeHeight_le_max
#print axioms HardySphericalGraph.sphere_graph_lower
#print axioms HardySphericalGraph.maxHeight_below_sphere
#print axioms HardySphericalGraph.active_graph_cap

#print axioms HardySphericalGraph.dyadic_active_graph_cap

end AvkhadievHardyProblem8
