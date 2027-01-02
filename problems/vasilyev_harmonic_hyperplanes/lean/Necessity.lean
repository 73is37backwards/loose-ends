module

public import problems.vasilyev_harmonic_hyperplanes.lean.Geometry

@[expose] public section

noncomputable section

namespace VasilyevReflection

def VanishesOn {d : ℕ} (f : Point d → ℝ) (H : NormalPlane d) : Prop :=
  ∀ x ∈ H.points, f x = 0

/-- A relative regular zero patch, obtained for a nonzero entire harmonic function vanishing
on a hyperplane by analytic Cauchy uniqueness and the implicit-function theorem. -/
def LocalZeroPatch {d : ℕ} (f : Point d → ℝ) (H : NormalPlane d) : Prop :=
  ∃ p ∈ H.points, ∃ r : ℝ, 0 < r ∧
    ∀ x : Point d, dist x p < r → f x = 0 → x ∈ H.points

def ZeroInvariant {d : ℕ} (f : Point d → ℝ) (g : EuclideanIso d) : Prop :=
  ∀ x, f (g x) = 0 ↔ f x = 0

/-- Schwarz reflection on the generators suffices for zero-set invariance under the whole
generated group. The resulting condition does not require the group to be discrete. -/
theorem zero_invariant_group {d m : ℕ} (H : Fin m → NormalPlane d)
    (f : Point d → ℝ)
    (hreflect : ∀ i x, f ((H i).mirror x) = - f x)
    {g : EuclideanIso d} (hg : g ∈ reflectionGroup H) : ZeroInvariant f g := by
  unfold reflectionGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    intro x
    rw [hreflect, neg_eq_zero]
  | one => intro x; rfl
  | mul g h hg hh ihg ihh =>
    intro x
    change f (g (h x)) = 0 ↔ f x = 0
    exact (ihg (h x)).trans (ihh x)
  | inv g hg ih =>
    intro x
    have hz := ih (g⁻¹ x)
    simpa using hz.symm

/-- A zero-preserving affine isometry close to the identity near a regular patch and at the
point one unit normal away preserves the entire signed normal coordinate. This is the key
new geometric step, not an assumed discreteness lemma. -/
theorem preserve_normal_near_patch {d : ℕ} (H : NormalPlane d) (f : Point d → ℝ)
    (hf : VanishesOn f H) {p : Point d} (hp : p ∈ H.points)
    {r : ℝ} (hr : 0 < r)
    (hpatch : ∀ x : Point d, dist x p < r → f x = 0 → x ∈ H.points)
    (g : EuclideanIso d) (hinv : ZeroInvariant f g)
    (hclose : ∀ x : Point d, ‖x‖ ≤ ‖p‖ + r + 1 →
      dist (g x) x < min (r / 2) (1 / 2)) :
    ∀ x, inner ℝ H.normal (g x) = inner ℝ H.normal x := by
  let A := g.linearIsometryEquiv
  have hp0 : inner ℝ H.normal p = H.offset := hp
  have hgp : inner ℝ H.normal (g p) = H.offset := by
    apply hpatch (g p) _ ((hinv p).mpr (hf p hp))
    exact lt_of_lt_of_le (hclose p (by linarith)) (by
      exact le_trans (min_le_left _ _) (by linarith))
  have hadd (v : Point d) : g (p + v) = A v + g p := by
    simpa [add_comm, A] using g.map_vadd p v
  have htangent (v : Point d) (hv : inner ℝ H.normal v = 0) :
      inner ℝ H.normal (A v) = 0 := by
    let t : ℝ := r / (2 * (‖v‖ + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have hb : ‖t • v‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hpt : p + t • v ∈ H.points := by
      change inner ℝ H.normal (p + t • v) = H.offset
      simp [inner_add_right, real_inner_smul_right, hp0, hv]
    have hpb : ‖p + t • v‖ ≤ ‖p‖ + r + 1 := by
      have := norm_add_le p (t • v)
      linarith
    have hpd : dist (p + t • v) p < r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hb
    have hgpt : inner ℝ H.normal (g (p + t • v)) = H.offset := by
      apply hpatch _ _ ((hinv _).mpr (hf _ hpt))
      calc
        dist (g (p + t • v)) p ≤ dist (g (p + t • v)) (p + t • v) +
          dist (p + t • v) p := dist_triangle _ _ _
        _ < r := by
          have hc := (hclose _ hpb).trans_le (min_le_left _ _)
          linarith
    rw [hadd, map_smul, inner_add_right, real_inner_smul_right, hgp] at hgpt
    have hz : t * inner ℝ H.normal (A v) = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_left ht.ne'
  let c : ℝ := inner ℝ H.normal (A H.normal)
  have hcformula (v : Point d) : inner ℝ H.normal (A v) = inner ℝ H.normal v * c := by
    have hz : inner ℝ H.normal (v - inner ℝ H.normal v • H.normal) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, H.normal_self, mul_one, sub_self]
    have hh := htangent _ hz
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at hh
    dsimp [c]
    linarith
  have hc_le : c ≤ 1 := by
    dsimp [c]
    calc
      _ ≤ ‖H.normal‖ * ‖A H.normal‖ := real_inner_le_norm _ _
      _ = 1 := by simp [H.unit_normal]
  have hc_pos : 0 < c := by
    have hpnb : ‖p + H.normal‖ ≤ ‖p‖ + r + 1 := by
      have hh := norm_add_le p H.normal
      rw [H.unit_normal] at hh
      linarith
    have hd := (hclose _ hpnb).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at hd
    have hC : inner ℝ H.normal (g (p + H.normal) - (p + H.normal)) = c - 1 := by
      rw [hadd, inner_sub_right, inner_add_right, inner_add_right, hgp, hp0, H.normal_self]
      dsimp [c]
      ring
    have hb := abs_real_inner_le_norm H.normal (g (p + H.normal) - (p + H.normal))
    rw [hC, H.unit_normal, one_mul] at hb
    have hh := neg_le_of_abs_le hb
    linarith
  have hc_ge : 1 ≤ c := by
    have hz := hcformula (A.symm H.normal)
    rw [LinearIsometryEquiv.apply_symm_apply, H.normal_self] at hz
    have hi : inner ℝ H.normal (A.symm H.normal) ≤ 1 := by
      calc
        _ ≤ ‖H.normal‖ * ‖A.symm H.normal‖ := real_inner_le_norm _ _
        _ = 1 := by simp [H.unit_normal]
    calc
      1 = inner ℝ H.normal (A.symm H.normal) * c := hz
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right hi hc_pos.le
      _ = c := one_mul _
  have hc : c = 1 := le_antisymm hc_le hc_ge
  intro x
  have hgx : g x = A (x - p) + g p := by
    convert hadd (x - p) using 1; abel
  rw [hgx, inner_add_right, hgp, hcformula, hc, mul_one, inner_sub_right, hp0]
  ring

/-- The reflection group of an arrangement with regular zero patches is discrete.
Here the finite family of patches is used to exhibit a common isolating neighbourhood. -/
theorem identity_isolated_of_patches {d m : ℕ} (H : Fin m → NormalPlane d)
    (f : Point d → ℝ)
    (hvan : ∀ i, VanishesOn f (H i))
    (hreflect : ∀ i x, f ((H i).mirror x) = - f x)
    (hlocal : ∀ i, LocalZeroPatch f (H i)) :
    IdentityIsolated (reflectionGroup H) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro g hg _
    exact identity_of_normal_coordinates H hg (fun i => Fin.elim0 i)
  choose p hp r hr hpatch using hlocal
  let R : ℝ := 1 + ∑ i, (‖p i‖ + r i + 1)
  have hR : 0 < R := by
    dsimp [R]
    have hnon : 0 ≤ ∑ i, (‖p i‖ + r i + 1) :=
      Finset.sum_nonneg fun i _ => by have := hr i; positivity
    linarith
  have hn : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ
    (fun i => min (r i / 2) (1 / 2)) hn
  let ε : ℝ := min (r i0 / 2) (1 / 2)
  have hε : 0 < ε := by dsimp [ε]; exact lt_min (by have := hr i0; positivity) (by norm_num)
  refine ⟨R, ε, hR, hε, ?_⟩
  intro g hg hgclose
  apply identity_of_normal_coordinates H hg
  intro i
  apply preserve_normal_near_patch (H i) f (hvan i) (hp i) (hr i) (hpatch i)
    g (zero_invariant_group H f hreflect hg)
  intro x hx
  have hRi : ‖p i‖ + r i + 1 ≤ R := by
    have hh : ‖p i‖ + r i + 1 ≤ ∑ j, (‖p j‖ + r j + 1) :=
      Finset.single_le_sum (f := fun j : Fin m => ‖p j‖ + r j + 1) (fun j _ => by have := hr j; positivity) (Finset.mem_univ i)
    dsimp [R]
    linarith
  exact (hgclose x (hx.trans hRi)).trans_le (hi0 i (Finset.mem_univ i))

end VasilyevReflection
