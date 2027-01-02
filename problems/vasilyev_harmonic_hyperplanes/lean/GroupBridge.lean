module

public import problems.vasilyev_harmonic_hyperplanes.lean.Orbit
public import problems.vasilyev_harmonic_hyperplanes.lean.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

noncomputable section

namespace VasilyevReflection

/-- Coordinate-free weakened form of the decomposition of a discrete Euclidean
group (Schmidt–Steinbach 2023, Theorems 2.4 and 2.2(ii), Lemma 3.6(i)).
U is the compact coordinate block, Uᗮ the space-group coordinate block, and c
is the conjugated coordinate origin. Only the finite projection kernel and
finite space-group point group are retained, not finiteness of the original
point group. -/
structure DiscreteSplitData {d : ℕ} (G : Subgroup (EuclideanIso d)) where
  U : Submodule ℝ (Point d)
  c : Point d
  preserveU : ∀ g ∈ G, ∀ u ∈ U, linearPart g u ∈ U
  shiftInOrthogonal : ∀ g ∈ G, g c - c ∈ Uᗮ
  finiteKernel : Set.Finite {g : EuclideanIso d | g ∈ G ∧
    ∀ v ∈ Uᗮ, g (c+v) = c+v}
  finiteRightLinear : Set.Finite (Set.range
    (fun g : G => fun v : Uᗮ => linearPart g.1 (v : Point d)))

/-- The published discrete-group structure theorem in the ordinary
operator-plus-translation norm topology (equivalently the matrix/vector topology). -/
def SchmidtSteinbachPremise (d : ℕ) : Prop :=
  ∀ G : Subgroup (EuclideanIso d), OperatorIdentityIsolated G → Nonempty (DiscreteSplitData G)

private theorem mirror_linearPart {d : ℕ} (H : NormalPlane d) (x : Point d) :
    linearPart H.mirror x = x - (2 * inner ℝ H.normal x) • H.normal := by
  change H.linearMirror x = _
  exact H.linearMirror_apply x

/-- A rank-one mirror whose linear part preserves U has its normal in
one of the two perpendicular blocks. This is the reflection-specific step
not asserted by the general discrete-group theorem. -/
theorem normal_mem_block {d : ℕ} (H : NormalPlane d) (U : Submodule ℝ (Point d))
    (hU : ∀ u ∈ U, linearPart H.mirror u ∈ U) :
    H.normal ∈ U ∨ H.normal ∈ Uᗮ := by
  by_cases hn : H.normal ∈ U
  · exact Or.inl hn
  · refine Or.inr ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    by_contra hinner
    have hh := U.sub_mem hu (hU u hu)
    rw [mirror_linearPart] at hh
    have he : u - (u - (2 * inner ℝ H.normal u) • H.normal) =
        (2 * inner ℝ H.normal u) • H.normal := by abel
    rw [he] at hh
    have hx : 2 * inner ℝ H.normal u ≠ 0 := by
      rw [real_inner_comm]
      exact mul_ne_zero (by norm_num) hinner
    have hm := U.smul_mem (2 * inner ℝ H.normal u)⁻¹ hh
    rw [smul_smul, inv_mul_cancel₀ hx, one_smul] at hm
    exact hn hm

private theorem mirror_fixes_right {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (p : DiscreteSplitData G) (H : NormalPlane d) (hG : H.mirror ∈ G)
    (hn : H.normal ∈ p.U) :
    ∀ v ∈ p.Uᗮ, H.mirror (p.c+v) = p.c+v := by
  have hh : H.mirror p.c - p.c ∈ p.U := by
    rw [H.mirror_apply]
    have he : p.c - (2 * (inner ℝ H.normal p.c - H.offset)) • H.normal - p.c =
      -((2 * (inner ℝ H.normal p.c - H.offset)) • H.normal) := by abel
    rw [he]
    exact p.U.neg_mem (p.U.smul_mem _ hn)
  have ho := p.shiftInOrthogonal _ hG
  have hz : inner ℝ (H.mirror p.c-p.c) (H.mirror p.c-p.c) = 0 :=
    (Submodule.mem_orthogonal _ _).mp ho _ hh
  rw [real_inner_self_eq_norm_sq] at hz
  have hnorm : ‖H.mirror p.c-p.c‖ = 0 := by nlinarith
  have hc : H.mirror p.c = p.c := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hc' : inner ℝ H.normal p.c = H.offset := (H.mirror_fixed_iff p.c).mp hc
  intro v hv
  apply (H.mirror_fixed_iff _).mpr
  change inner ℝ H.normal (p.c+v) = H.offset
  rw [inner_add_right, hc', (Submodule.mem_orthogonal _ _).mp hv _ hn, add_zero]

private theorem mirror_fixes_left {d : ℕ} (H : NormalPlane d)
    (U : Submodule ℝ (Point d)) (hn : H.normal ∈ Uᗮ) :
    ∀ u ∈ U, linearPart H.mirror u = u := by
  intro u hu
  rw [mirror_linearPart, real_inner_comm,
    (Submodule.mem_orthogonal _ _).mp hn _ hu]
  simp

/-- Each reflection word has the same left linear restriction as a genuine
element in the finite kernel fixing the entire translated right block.
No a priori finiteness of the full point group is used. -/
theorem left_restriction_in_kernel {d m : ℕ} (H : Fin m → NormalPlane d)
    (p : DiscreteSplitData (reflectionGroup H)) {g : EuclideanIso d}
    (hg : g ∈ reflectionGroup H) :
    ∃ l ∈ reflectionGroup H, (∀ v ∈ p.Uᗮ, l (p.c+v) = p.c+v) ∧
      ∀ u ∈ p.U, linearPart l u = linearPart g u := by
  let G := reflectionGroup H
  change g ∈ Subgroup.closure (Set.range fun i => (H i).mirror) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hm =>
    obtain ⟨i,rfl⟩ := hm
    have hg : (H i).mirror ∈ G := Subgroup.subset_closure ⟨i,rfl⟩
    rcases normal_mem_block (H i) p.U (p.preserveU _ hg) with hn | hn
    · exact ⟨(H i).mirror, hg, mirror_fixes_right p (H i) hg hn, fun _ _ => rfl⟩
    · exact ⟨1, G.one_mem, fun _ _ => rfl, fun u hu => (mirror_fixes_left (H i) p.U hn u hu).symm⟩
  | one => exact ⟨1, G.one_mem, fun _ _ => rfl, fun _ _ => rfl⟩
  | mul g h hg hh ihg ihh =>
    obtain ⟨l,hl,hfix,heq⟩ := ihg
    obtain ⟨k,hk,hfix',heq'⟩ := ihh
    refine ⟨l*k,G.mul_mem hl hk, ?_, ?_⟩
    · intro v hv
      change l (k (p.c+v)) = p.c+v
      rw [hfix' _ hv,hfix _ hv]
    · intro u hu
      rw [map_mul,map_mul]
      change linearPart l (linearPart k u) = linearPart g (linearPart h u)
      rw [heq' _ hu, heq _ (p.preserveU _ hh _ hu)]
  | inv g hg ih =>
    obtain ⟨l,hl,hfix,heq⟩ := ih
    refine ⟨l⁻¹,G.inv_mem hl,?_,?_⟩
    · intro v hv
      exact (l.symm_apply_eq).2 (hfix _ hv).symm
    · intro u hu
      rw [map_inv,map_inv]
      apply (linearPart l).injective
      have hh := heq (linearPart g⁻¹ u) (p.preserveU _ (G.inv_mem hg) _ hu)
      change linearPart l (linearPart g⁻¹ u) = linearPart g (linearPart g⁻¹ u) at hh
      rw [map_inv] at hh
      simpa using hh.symm

/-- The original point group is finite for a reflection-generated discrete
Euclidean group. The source decomposition only supplies finite data on
the two separate blocks; the reflection-specific extraction is internal. -/
theorem finite_point_group_from_split {d m : ℕ} (H : Fin m → NormalPlane d)
    (p : DiscreteSplitData (reflectionGroup H)) :
    Finite (PointGroup (reflectionGroup H)) := by
  classical
  let G := reflectionGroup H
  let A : Set (p.U → Point d) :=
    (fun l : EuclideanIso d => fun u : p.U => linearPart l (u : Point d)) ''
      {l : EuclideanIso d | l ∈ G ∧ ∀ v ∈ p.Uᗮ, l (p.c+v) = p.c+v}
  let B : Set (p.Uᗮ → Point d) := Set.range (fun g : G => fun v : p.Uᗮ => linearPart g.1 (v : Point d))
  have hA : A.Finite := p.finiteKernel.image _
  have hB : B.Finite := p.finiteRightLinear
  let : Fintype A := hA.fintype
  let : Fintype B := hB.fintype
  let F : PointGroup G → A × B := fun k =>
    (⟨fun u => k.1 (u : Point d), by
      obtain ⟨g,hg,hkg⟩ := k.2
      obtain ⟨l,hl,hfix,heq⟩ := left_restriction_in_kernel H p hg
      exact ⟨l,⟨hl,hfix⟩,funext (fun u => by change linearPart l (u : Point d) = k.1 (u : Point d); rw [heq _ u.property,hkg])⟩⟩,
     ⟨fun v => k.1 (v : Point d), by
      obtain ⟨g,hg,hkg⟩ := k.2
      exact ⟨⟨g,hg⟩,funext (fun v => by change linearPart g (v : Point d) = k.1 (v : Point d); rw [hkg])⟩⟩)
  apply Finite.of_injective F
  intro k l he
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  let u := p.U.starProjection x
  let v := x-u
  have hu : u ∈ p.U := p.U.starProjection_apply_mem _
  have hv : v ∈ p.Uᗮ := p.U.sub_starProjection_mem_orthogonal _
  have hx : x = u+v := by dsimp [u,v]; abel
  have heu : k.1 u = l.1 u := by
    have h := congrArg (fun z : A × B => z.1.1 ⟨u,hu⟩) he
    exact h
  have hev : k.1 v = l.1 v := by
    have h := congrArg (fun z : A × B => z.2.1 ⟨v,hv⟩) he
    exact h
  rw [hx,map_add,map_add,heu,hev]

theorem finite_point_group_of_discrete_reflections {d m : ℕ}
    (H : Fin m → NormalPlane d) (hi : IdentityIsolated (reflectionGroup H))
    (p : SchmidtSteinbachPremise d) : Finite (PointGroup (reflectionGroup H)) := by
  obtain ⟨q⟩ := p _ ((identityIsolated_iff_operator _).mp hi)
  exact finite_point_group_from_split H q

end VasilyevReflection
