module

public import problems.radnaasumberel_weighted_hull_areas.lean.ConvexOrder

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set Finset Filter
open scoped BigOperators Topology
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance allKLabelDecEq : DecidableEq ι := Classical.decEq ι

def kPhiSum (k:ℕ) (φ:ℝ→ℝ) (p:ι→P) : ℝ :=
    ∑ J∈(Finset.univ:Finset ι).powersetCard k,φ (normalizedSubsetArea p J)

def balancedHitValue (n k:ℕ) (φ:ℝ→ℝ) : ℝ :=
    (Nat.choose n k:ℝ)*φ 0+(hitCount (balancedCluster n) k:ℝ)*(φ 1-φ 0)

lemma weightedPhi_ones (k:ℕ) (φ:ℝ→ℝ) (p:ι→P) :
    weightedPhi ((Finset.univ:Finset ι).powersetCard k) (fun _=>1) φ p=kPhiSum k φ p := by
  simp [weightedPhi,kPhiSum]

lemma hitWeight_ones (r:ι→Fin 3) (k:ℕ) :
    hitWeight ((Finset.univ:Finset ι).powersetCard k) (fun _=>1) r=(hitCount r k:ℝ) := by
  unfold hitWeight hitCount
  rw [←Finset.sum_filter]
  simp

lemma endpointValue_ones (r:ι→Fin 3) (k:ℕ) (φ:ℝ→ℝ) :
    endpointValue ((Finset.univ:Finset ι).powersetCard k) (fun _=>1) φ r=
      (Nat.choose (Fintype.card ι) k:ℝ)*φ 0+(hitCount r k:ℝ)*(φ 1-φ 0) := by
  unfold endpointValue
  rw [hitWeight_ones]
  simp

lemma balanced_hit_formula (n k:ℕ) (hk:0<k) :
    (hitCount (balancedCluster n) k:ℤ)=hitPoly (n/3) ((n+1)/3) ((n+2)/3) k := by
  rw [hitCount_formula _ k hk,show fiberCount (balancedCluster n) 0=n/3 from cluster_card_zero n,
    show fiberCount (balancedCluster n) 1=(n+1)/3 from cluster_card_one n,
    show fiberCount (balancedCluster n) 2=(n+2)/3 from cluster_card_two n]

/-- Sharp convex-order inequality for every subset size, with a single
    balanced triangle configuration as maximizer. -/
theorem all_k_convex_order {n:ℕ} (p:Fin n→P) (hp:0<labelHull p) (k:ℕ) (φ:ℝ→ℝ)
    (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) (hmono:φ 0≤φ 1) :
    kPhiSum k φ p≤balancedHitValue n k φ := by
  obtain ⟨r,hr⟩:=weightedPhi_le_some_hit ((Finset.univ:Finset (Fin n)).powersetCard k) (fun _=>1)
    (fun _=>zero_le_one) φ hφ hmono p hp
  rw [weightedPhi_ones,endpointValue_ones] at hr
  simp only [Fintype.card_fin] at hr
  refine hr.trans ?_
  unfold balancedHitValue
  have H:(hitCount r k:ℝ)≤(hitCount (balancedCluster n) k:ℝ):=by exact_mod_cast hitCount_le_balanced_all n k r
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hmono))

def balancedTriangle (n:ℕ) : Fin n→P := dilate (Real.sqrt 2)∘cluster (balancedCluster n) 0

lemma balancedTriangle_area (n:ℕ) (hn:3≤n) : labelHull (balancedTriangle n)=1 := by
  unfold balancedTriangle
  rw [labelHull_dilate,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),labelHull_cluster_zero _ (balancedCluster_surjective n hn)]
  norm_num

/-- The same balanced triangle family attains every k and every endpoint-convex
    objective at once; no continuity or convexity is needed for this identity. -/
theorem balancedTriangle_all_k (n:ℕ) (hn:3≤n) (k:ℕ) (φ:ℝ→ℝ) :
    kPhiSum k φ (balancedTriangle n)=balancedHitValue n k φ := by
  rw [←weightedPhi_ones,balancedTriangle,weightedPhi_dilate (by positivity : Real.sqrt (2:ℝ)≠0),
    weightedPhi_cluster_zero _ (balancedCluster_surjective n hn),endpointValue_ones]
  simp [balancedHitValue]

theorem balancedTriangle_dominates {n:ℕ} (hn:3≤n) (p:Fin n→P) (hp:0<labelHull p) :
    ∀ k:ℕ,∀ φ:ℝ→ℝ,ConvexOn ℝ (Icc (0:ℝ) 1) φ→φ 0≤φ 1→
      kPhiSum k φ p≤kPhiSum k φ (balancedTriangle n) := by
  intro k φ hφ hmono
  rw [balancedTriangle_all_k n hn]
  exact all_k_convex_order p hp k φ hφ hmono

def strictUnitKValues (n k:ℕ) (φ:ℝ→ℝ) : Set ℝ :=
    {v | ∃ p:Fin n→P,strictSupport p ∧ labelHull p=1 ∧ v=kPhiSum k φ p}

theorem all_k_strict_lub (n k:ℕ) (hn:3≤n) (φ:ℝ→ℝ)
    (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) (hmono:φ 0≤φ 1)
    (h0:ContinuousWithinAt φ (Icc (0:ℝ) 1) 0) (h1:ContinuousWithinAt φ (Icc (0:ℝ) 1) 1) :
    IsLUB (strictUnitKValues n k φ) (balancedHitValue n k φ) := by
  constructor
  · intro v hv
    obtain ⟨p,_,hp,rfl⟩:=hv
    exact all_k_convex_order p (by rw [hp];norm_num) k φ hφ hmono
  · intro v hv
    by_contra! h
    obtain ⟨p,hp,harea,hlarge⟩ := weightedPhi_strict_approx (balancedCluster n) (balancedCluster_surjective n hn)
      ((Finset.univ:Finset (Fin n)).powersetCard k) (fun _=>1) φ h0 h1 (show 0<balancedHitValue n k φ-v by linarith)
    rw [endpointValue_ones,weightedPhi_ones,Fintype.card_fin] at hlarge
    have H:=hv (show kPhiSum k φ p∈strictUnitKValues n k φ from ⟨p,hp,harea,rfl⟩)
    unfold balancedHitValue at *
    linarith

#print axioms balanced_hit_formula
#print axioms all_k_convex_order
#print axioms balancedTriangle_dominates
#print axioms all_k_strict_lub
end Radnaasumberel
