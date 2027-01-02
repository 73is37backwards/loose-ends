module

public import problems.vasilyev_harmonic_hyperplanes.lean.Orbit
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Order.Filter.Finite

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators
open Filter

namespace VasilyevReflection

/-- A spanning integer submodule contains a vector avoiding any finite list of
nonzero real linear maps: take integer multiples successively, avoiding the
finitely many cancellation values. -/
private theorem lattice_avoids_finset {X Y ι : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : Submodule ℤ X) (hL : Submodule.span ℝ (L : Set X) = ⊤)
    (f : ι → X →ₗ[ℝ] Y) (S : Finset ι) (hf : ∀ i ∈ S, f i ≠ 0) :
    ∃ x ∈ L, ∀ i ∈ S, f i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, L.zero_mem, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x, hx, hxs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hfy : ∃ y ∈ L, f i y ≠ 0 := by
      by_contra! h
      have hker : Submodule.span ℝ (L : Set X) ≤ LinearMap.ker (f i) :=
        Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (h z hz))
      rw [hL, top_le_iff] at hker
      exact hf i (Finset.mem_insert_self _ _) (LinearMap.ker_eq_top.mp hker)
    obtain ⟨y, hy, hiy⟩ := hfy
    have he (j : ι) (hj : j ∈ insert i S) :
        ∀ᶠ n : ℕ in atTop, f j (x + n • y) ≠ 0 := by
      by_cases hjy : f j y = 0
      · have hjx : f j x ≠ 0 := by
          rcases Finset.mem_insert.mp hj with h | h
          · subst j; exact False.elim (hiy hjy)
          · exact hxs j h
        exact Filter.Eventually.of_forall (fun n => by simp [map_add, map_nsmul, hjy, hjx])
      · by_cases hroot : ∃ n : ℕ, f j (x + n • y) = 0
        · obtain ⟨n₀, hn₀⟩ := hroot
          filter_upwards [eventually_gt_atTop n₀] with n hn
          intro hz
          have heq : f j (x + n • y) = f j (x + n₀ • y) := hz.trans hn₀.symm
          simp only [map_add, map_nsmul, add_right_inj] at heq
          rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at heq
          have heq' : (n : ℝ) = (n₀ : ℝ) := smul_left_injective ℝ hjy heq
          exact (ne_of_gt hn) (by exact_mod_cast heq')
        · exact Filter.Eventually.of_forall (fun n hn => hroot ⟨n, hn⟩)
    have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ insert i S, f j (x + n • y) ≠ 0 :=
      (eventually_all_finset (insert i S)).mpr he
    obtain ⟨n, hn⟩ := hall.exists
    exact ⟨x + n • y, L.add_mem hx (L.nsmul_mem hy n), hn⟩

/-- A vector detecting every nontrivial restriction of a finite linear group to
one subspace, and lying in any given spanning integer submodule of that subspace. -/
private theorem exists_regular_on {d : ℕ} (K : Subgroup (OrthogonalGroup d)) [Finite K]
    (V : Submodule ℝ (E d)) (hV : V ≠ ⊥)
    (L : Submodule ℤ V) (hL : Submodule.span ℝ (L : Set V) = ⊤) :
    ∃ x ∈ L, x ≠ 0 ∧ ∀ k : K, k.1 (x : E d) = x → ∀ v : V, k.1 (v : E d) = v := by
  classical
  let I := {k : K // ∃ v : V, k.1 (v : E d) ≠ v}
  let _ : Fintype I := Fintype.ofFinite I
  let f : Option I → V →ₗ[ℝ] E d := fun i => match i with
    | none => V.subtype
    | some k => k.1.1.toLinearMap.comp V.subtype - V.subtype
  have hf (i : Option I) : f i ≠ 0 := by
    cases i with
    | none =>
      obtain ⟨x, hx, hx0⟩ := V.ne_bot_iff.mp hV
      intro h
      have hz := DFunLike.congr_fun h ⟨x, hx⟩
      exact hx0 (by simpa [f] using hz)
    | some i =>
      obtain ⟨x, hx⟩ := i.2
      intro h
      have hz := DFunLike.congr_fun h x
      exact hx (sub_eq_zero.mp (by simpa [f] using hz))
  obtain ⟨x, hx, hfx⟩ := lattice_avoids_finset L hL f Finset.univ (fun i _ => hf i)
  have hx0 : x ≠ 0 := by
    intro h
    exact hfx none (Finset.mem_univ _) (by simp [h])
  refine ⟨x, hx, hx0, ?_⟩
  intro k hk v
  by_contra h
  let i : I := ⟨k, v, h⟩
  exact hfx (some i) (Finset.mem_univ _) (by simp [f, i, hk])

private theorem inner_nondegenerate (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (innerₗ V).Nondegenerate := by
  constructor <;> intro x hx <;> simpa using hx x

private theorem norm_scale {d : ℕ} {a b : E d} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ‖t • a‖ = ‖b‖ := by
  refine ⟨‖b‖/‖a‖, div_ne_zero (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr ha), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)

/-- A proper translation span with a real basis carrying its translations on
integer coordinates admits a regular isotropic frequency for any finite point group.
No invariance assumption on the span is needed. -/
theorem exists_regular_period_pair {d r : ℕ} (hd : 2 ≤ d) (K : Subgroup (OrthogonalGroup d))
    [Finite K] (V : Submodule ℝ (E d)) (hV : V ≠ ⊤) (B : Module.Basis (Fin r) ℝ V)
    (L : Set (E d)) (hL : ∀ v ∈ L, ∃ n : Fin r → ℤ, v = ∑ i, n i • (B i : E d)) :
    ∃ a b : E d, ‖a‖ = ‖b‖ ∧ inner ℝ a b = 0 ∧ RegularPair K a b ∧
      (∀ v ∈ L, inner ℝ a v = 0 ∧ ∃ n : ℤ, inner ℝ b v = n * (2 * Real.pi)) := by
  classical
  have hW : Vᗮ ≠ ⊥ := fun h => hV (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨a₀, _, ha₀, haReg⟩ := exists_regular_on K Vᗮ hW (⊤ : Submodule ℤ Vᗮ) (by simp)
  have ha0 : (a₀ : E d) ≠ 0 := fun h => ha₀ (Subtype.ext h)
  have hVmem : ∀ v ∈ L, v ∈ V := by
    intro v hv
    obtain ⟨n, hn⟩ := hL v hv
    rw [hn]
    exact V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (B i).2 _
  by_cases hzero : V = ⊥
  · have hline : ℝ ∙ (a₀ : E d) ≠ ⊤ := by
      intro he
      have h := finrank_span_singleton (K := ℝ) ha0
      rw [he, finrank_top, finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨b₀, hb₀, hb0⟩ := (ℝ ∙ (a₀ : E d))ᗮ.ne_bot_iff.mp
      (fun h => hline (Submodule.orthogonal_eq_bot_iff.mp h))
    obtain ⟨t, ht, hnorm⟩ := norm_scale ha0 hb0
    let a : E d := t • (a₀ : E d)
    refine ⟨a, b₀, hnorm, ?_, ?_, ?_⟩
    · rw [show a = t • (a₀ : E d) by rfl, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hb₀, mul_zero]
    · intro k hk _
      have hk0 : k.1 (a₀ : E d) = a₀ := by
        change k.1 (t • (a₀ : E d)) = t • (a₀ : E d) at hk
        rw [map_smul] at hk
        exact smul_right_injective (M := E d) ht hk
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro x
      have hx : x ∈ Vᗮ := by rw [hzero, Submodule.bot_orthogonal_eq_top]; simp
      exact haReg k hk0 ⟨x, hx⟩
    · intro v hv
      have h := hVmem v hv
      rw [hzero, Submodule.mem_bot] at h
      subst v
      exact ⟨by simp, 0, by simp⟩
  · let Q : Submodule ℤ V := Submodule.span ℤ (Set.range B)
    let D : Submodule ℤ V := LinearMap.BilinForm.dualSubmodule (innerₗ V) Q
    have hD : Submodule.span ℝ (D : Set V) = ⊤ := by
      rw [show D = Submodule.span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ V) (inner_nondegenerate V) B)) by
        exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ (inner_nondegenerate V) B]
      rw [Submodule.span_span_of_tower, Module.Basis.span_eq]
    obtain ⟨b₀, hb₀, hb0, hbReg⟩ := exists_regular_on K V hzero D hD
    have hb0' : (b₀ : E d) ≠ 0 := fun h => hb0 (Subtype.ext h)
    let s : ℝ := 2 * Real.pi
    have hs : s ≠ 0 := by dsimp [s]; positivity
    let b : E d := s • (b₀ : E d)
    have hb : b ≠ 0 := smul_ne_zero hs hb0'
    obtain ⟨t, ht, hnorm⟩ := norm_scale ha0 hb
    let a : E d := t • (a₀ : E d)
    refine ⟨a, b, hnorm, ?_, ?_, ?_⟩
    · have horth : inner ℝ (a₀ : E d) (b₀ : E d) = 0 :=
        (Submodule.mem_orthogonal' V (a₀ : E d)).mp a₀.2 _ b₀.2
      dsimp [a,b]
      rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
    · intro k hk hkb
      have hk0 : k.1 (a₀ : E d) = a₀ := by
        change k.1 (t • (a₀ : E d)) = t • (a₀ : E d) at hk
        rw [map_smul] at hk
        exact smul_right_injective (M := E d) ht hk
      have hkb0 : k.1 (b₀ : E d) = b₀ := by
        change k.1 (s • (b₀ : E d)) = s • (b₀ : E d) at hkb
        rw [map_smul] at hkb
        exact smul_right_injective (M := E d) hs hkb
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro x
      have hx : x ∈ V ⊔ Vᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; simp
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, hbReg k hkb0 ⟨u,hu⟩, haReg k hk0 ⟨w,hw⟩]
      rfl
    · intro v hv
      have hvV := hVmem v hv
      have hav : inner ℝ a v = 0 := by
        dsimp [a]
        rw [real_inner_smul_left, (Submodule.mem_orthogonal' V (a₀ : E d)).mp a₀.2 v hvV, mul_zero]
      refine ⟨hav, ?_⟩
      let w : V := ⟨v,hvV⟩
      have hw : w ∈ Q := by
        obtain ⟨n, hn⟩ := hL v hv
        have he : w = ∑ i, n i • B i := by
          apply Subtype.ext
          simpa [w] using hn
        rw [he]
        exact Q.sum_mem fun i _ => Q.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
      have hpair := (LinearMap.BilinForm.mem_dualSubmodule (innerₗ V)).mp hb₀ w hw
      obtain ⟨z, hz⟩ := Submodule.mem_one.mp hpair
      refine ⟨z, ?_⟩
      change (z : ℝ) = inner ℝ (b₀ : E d) v at hz
      dsimp [b,s]
      rw [real_inner_smul_left, ← hz, mul_comm]

end VasilyevReflection
