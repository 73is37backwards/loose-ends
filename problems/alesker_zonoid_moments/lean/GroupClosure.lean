module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import problems.alesker_zonoid_moments.lean.MixedTile
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Topology.Order.OrderClosed
@[expose] public section
namespace AleskerMoment
open scoped BigOperators Topology
open Finset Filter MvPolynomial
noncomputable section

/-- Flatten a finite collection of finite index sets. -/
theorem sum_flatten {m n : ℕ} {r : Fin m → ℕ} {V : Type*} [AddCommMonoid V]
    (e : Fin n ≃ (Σ i : Fin m, Fin (r i))) (f : ∀ i, Fin (r i) → V) :
    ∑ j : Fin n, f (e j).1 (e j).2 = ∑ i : Fin m, ∑ k : Fin (r i), f i k := by
  calc
    _ = ∑ j : (Σ i : Fin m, Fin (r i)), f j.1 j.2 :=
      Fintype.sum_equiv e _ _ (fun j=>rfl)
    _ = _ := Fintype.sum_sigma' _

/-- Literal set equality, independently of any moment theorem: replacing
summands by their segment decomposition simply identifies segment variables. -/
theorem weightedSum_flatten {d m n : ℕ} {r : Fin m → ℕ}
    (e : Fin n ≃ (Σ i : Fin m, Fin (r i))) (u : ∀ i, Fin (r i) → Vec d)
    (lam : Fin m → ℝ) :
    weightedSum (fun j : Fin n=>centeredSegment (u (e j).1 (e j).2))
      (fun j=>lam (e j).1) =
    weightedSum (fun i : Fin m=>weightedSum (fun k : Fin (r i)=>centeredSegment (u i k)) (fun _=>1)) lam := by
  classical
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    let v : ∀ i, Fin (r i) → Vec d := fun i k=>z (e.symm ⟨i,k⟩)
    refine ⟨fun i=>∑ k : Fin (r i), v i k,?_ ,?_⟩
    · intro i
      refine ⟨v i,?_ ,?_⟩
      · intro k
        have H:=hz (e.symm ⟨i,k⟩)
        change z (e.symm ⟨i,k⟩) ∈ centeredSegment (u (e (e.symm ⟨i,k⟩)).1 (e (e.symm ⟨i,k⟩)).2) at H
        rw [e.apply_symm_apply] at H
        exact H
      · simp
    · have hflat := sum_flatten e (fun i k=>lam i • v i k)
      simpa [v,Finset.smul_sum] using hflat
  · rintro ⟨z,hz,rfl⟩
    choose v hv hsum using hz
    refine ⟨fun j=>v (e j).1 (e j).2,fun j=>hv (e j).1 (e j).2,?_⟩
    have heq : ∀ i,z i=∑ k : Fin (r i),v i k := by
      intro i
      simpa using hsum i
    simp_rw [heq,Finset.smul_sum]
    exact (sum_flatten e (fun i k=>lam i • v i k)).symm

/-- A polynomial weight has nonnegative coefficients for every finite
family of centered segments. -/
def SegmentPositive (d : ℕ) (W : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ (m : ℕ) (u : Fin m → Vec d) (P : MvPolynomial (Fin m) ℝ),
    MomentPoly (fun i=>centeredSegment (u i)) (fun x=>eval x W) P → CoeffPositive P

def ZonotopePositive (d : ℕ) (W : MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set (Vec d)) (P : MvPolynomial (Fin m) ℝ),
    (∀ i,CenteredZonotope (K i)) → MomentPoly K (fun x=>eval x W) P → CoeffPositive P

/-- Identify the variables belonging to each Minkowski summand in the
flattened family. Polynomial existence is the published standard theorem. -/
theorem zonotope_positive_of_segment_positive {d : ℕ} {W : MvPolynomial (Fin d) ℝ}
    (hpoly : PublishedMomentPolynomiality) (hSeg : SegmentPositive d W) :
    ZonotopePositive d W := by
  classical
  intro m K P hK hP
  choose r u hu using hK
  let n:=Fintype.card (Σ i : Fin m, Fin (r i))
  let e : Fin n ≃ (Σ i : Fin m, Fin (r i)):= (Fintype.equivFin _).symm
  let U : Fin n → Vec d := fun j=>u (e j).1 (e j).2
  let label : Fin n → Fin m := fun j=>(e j).1
  obtain ⟨Q,_,hQ⟩:=hpoly d n (fun j=>centeredSegment (U j)) W
    (fun j=>centeredSegment_zonoid (U j))
  have hQpos:=hSeg n U Q hQ
  have hRename:MomentPoly K (fun x=>eval x W) (rename label Q) := by
    intro lam hlam
    rw [eval_rename]
    rw [hQ (lam∘label) (fun j=>hlam (label j))]
    have H:weightedSum (fun j=>centeredSegment (U j)) (lam∘label)=weightedSum K lam:=by
      rw [show K=(fun i=>weightedSum (fun k : Fin (r i)=>centeredSegment (u i k)) (fun _=>1)) by funext i; exact hu i]
      exact weightedSum_flatten e u lam
    rw [H]
  have heq:P=rename label Q := polynomial_ext_nonnegative (fun lam hlam=>(hP lam hlam).trans (hRename lam hlam).symm)
  rw [heq]
  exact coeff_positive_rename Q hQpos label

/-- Every coefficientwise limit of nonnegative-coefficient polynomials
has nonnegative coefficients. -/
theorem coeff_positive_limit {ι:Type*} {P:MvPolynomial ι ℝ} {Pn:ℕ→MvPolynomial ι ℝ}
    (hP:∀ n,CoeffPositive (Pn n))
    (hlim:∀ c,Tendsto (fun n=>(Pn n).coeff c) atTop (𝓝 (P.coeff c))) :
    CoeffPositive P := by
  intro c
  exact ge_of_tendsto' (hlim c) (fun n=>hP n c)

theorem centeredZonotope_zonoid {d:ℕ} (K:Set (Vec d)) (hK:CenteredZonotope K) : CenteredZonoid K := by
  obtain ⟨m,u,rfl⟩:=hK
  let S:=fun i:Fin m=>centeredSegment (u i)
  have hScompact : ∀ i,IsCompact (S i) := fun i=>(centeredSegment_zonoid (u i)).2.1
  have hSnonempty : ∀ i,(S i).Nonempty := fun i=>(centeredSegment_zonoid (u i)).1
  have hCompact:IsCompact (weightedSum S (fun _=>1)):=by
    have H : weightedSum S (fun _=>1)=(fun z:Fin m→Vec d=>∑ i,z i) '' (Set.pi Set.univ S) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,fun i _=>hz i,by simp⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z,fun i=>hz i (Set.mem_univ _),by simp⟩
    rw [H]
    exact (isCompact_univ_pi (fun i=>hScompact i)).image (continuous_finsetSum _ (fun i _=>continuous_apply i))
  refine ⟨?_,hCompact,fun _=>weightedSum S (fun _=>1),fun _=>⟨m,u,rfl⟩,?_⟩
  · choose z hz using hSnonempty
    exact ⟨_,z,hz,rfl⟩
  · change Tendsto (fun _ : ℕ=>Metric.hausdorffDist (weightedSum S (fun _=>1)) (weightedSum S (fun _=>1))) atTop (𝓝 0)
    simpa only [Metric.hausdorffDist_self_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=> (0:ℝ)) atTop (𝓝 0))

/-- Lift finite-zonotope positivity to zonoids, using actual Hausdorff
approximation in their definition and the explicit continuity premise. -/
theorem zonoid_positive_of_zonotope_positive {d : ℕ} {W : MvPolynomial (Fin d) ℝ}
    (hpoly : PublishedMomentPolynomiality) (hcont : PublishedMomentContinuity)
    (hZ : ZonotopePositive d W) :
    ∀ (m : ℕ) (K : Fin m → Set (Vec d)) (P : MvPolynomial (Fin m) ℝ),
      (∀ i,CenteredZonoid (K i)) → MomentPoly K (fun x=>eval x W) P → CoeffPositive P := by
  classical
  intro m K P hK hP
  have hseq:∀ i,∃ Z:ℕ→Set (Vec d),(∀ n,CenteredZonotope (Z n)) ∧
      Tendsto (fun n=>Metric.hausdorffDist (Z n) (K i)) atTop (𝓝 0):=fun i=>(hK i).2.2
  choose Z hZono hlim using hseq
  let Kn : ℕ→Fin m→Set (Vec d) := fun n i=>Z i n
  have hKn : ∀ n i,CenteredZonoid (Kn n i):=fun n i=>centeredZonotope_zonoid _ (hZono i n)
  have hp:∀ n,∃ Q:MvPolynomial (Fin m) ℝ, Q.totalDegree≤d+W.totalDegree ∧
      MomentPoly (Kn n) (fun x=>eval x W) Q := fun n=>hpoly d m (Kn n) W (hKn n)
  choose Pn hd hp using hp
  apply coeff_positive_limit (fun n=>hZ m (Kn n) (Pn n) (fun i=>hZono i n) (hp n))
  exact hcont d m K Kn W P Pn hK hKn hlim hP hp

theorem zonoid_positive_of_segment_positive {d : ℕ} {W : MvPolynomial (Fin d) ℝ}
    (hpoly : PublishedMomentPolynomiality) (hcont : PublishedMomentContinuity)
    (hSeg : SegmentPositive d W) :
    ∀ (m : ℕ) (K : Fin m → Set (Vec d)) (P : MvPolynomial (Fin m) ℝ),
      (∀ i,CenteredZonoid (K i)) → MomentPoly K (fun x=>eval x W) P → CoeffPositive P :=
  zonoid_positive_of_zonotope_positive hpoly hcont (zonotope_positive_of_segment_positive hpoly hSeg)

end
#print axioms weightedSum_flatten
#print axioms zonotope_positive_of_segment_positive
#print axioms zonoid_positive_of_segment_positive
end AleskerMoment
