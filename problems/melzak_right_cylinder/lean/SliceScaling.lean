module
public import problems.melzak_right_cylinder.lean.MeasureBasic
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set
open scoped Pointwise
noncomputable section

variable {n : ℕ}

theorem slice_homothety_eq {K : Set (E n)} {c : E n} {r : ℝ} (hr : 0 < r)
    {u : E n} (hu : ‖u‖ = 1) (s : ℝ) {y₀ : Perp u}
    (hc : c = (y₀ : E n) + inner ℝ u c • u) :
    slice (homothety K c r) u s = (fun y : Perp u => y₀ + r • y) ''
      slice K u ((s-inner ℝ u c)/r) := by
  ext z; constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy⟩ := coord_repr hu x
    have he' : ((y₀ + r • y : Perp u) : E n) +
        (inner ℝ u c + r * inner ℝ u x) • u = (z : E n) + s • u := by
      calc
        _ = ((y₀ : E n) + inner ℝ u c • u) +
            r • ((y : E n) + inner ℝ u x • u) := by
          simp only [Submodule.coe_add, Submodule.coe_smul, add_smul, smul_add, smul_smul]
          abel
        _ = c + r • x := by nth_rw 1 [← hc]; rw [← hy]
        _ = _ := he
    obtain ⟨hzy,hs⟩ := coord_unique hu he'
    have ht : inner ℝ u x = (s-inner ℝ u c)/r := by
      apply (eq_div_iff hr.ne').mpr; linarith
    refine ⟨y, ?_, hzy⟩
    change (y : E n) + ((s-inner ℝ u c)/r) • u ∈ K
    rw [← ht, ← hy]; exact hx
  · rintro ⟨y,hy,rfl⟩
    refine ⟨(y : E n) + ((s-inner ℝ u c)/r) • u, hy, ?_⟩
    calc
      _ = ((y₀ : E n) + inner ℝ u c • u) +
          r • ((y : E n) + ((s-inner ℝ u c)/r) • u) := by rw [← hc]
      _ = ((y₀ + r • y : Perp u) : E n) + s • u := by
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
        have h : r * ((s-inner ℝ u c)/r) = s-inner ℝ u c := by field_simp
        rw [h, sub_smul]
        abel

theorem slice_homothety_zero {K : Set (E n)} {c : E n} {u : E n} (hu : ‖u‖ = 1)
    (s : ℝ) {y₀ : Perp u} (hc : c = (y₀ : E n) + inner ℝ u c • u) :
    slice (homothety K c 0) u s ⊆ {y₀} := by
  rintro z ⟨x,_,he⟩
  simp only [zero_smul, add_zero] at he
  have he' : (y₀ : E n) + inner ℝ u c • u = (z : E n) + s • u := hc.symm.trans he
  exact mem_singleton_iff.mpr (coord_unique hu he').1.symm

theorem area_homothety_bound (hn : 2 ≤ n) {K : Set (E n)} {c : E n} {r M : ℝ}
    (hr : 0 ≤ r) (_hM : 0 ≤ M) (h : ∀ u s, ‖u‖ = 1 → area K u s ≤ M)
    {u : E n} (s : ℝ) (hu : ‖u‖ = 1) : area (homothety K c r) u s ≤ r^(n-1)*M := by
  obtain ⟨y₀,hc⟩ := coord_repr hu c
  rcases hr.eq_or_lt with rfl | hr
  · have hzero : vol ({y₀} : Set (Perp u)) = 0 := by
      have he : (fun y : Perp u => y₀ + (0:ℝ) • y) '' ({0} : Set (Perp u)) = {y₀} := by simp
      rw [← he, homothety_vol_gen ({0} : Set (Perp u)) y₀ 0 (by norm_num), perp_finrank hu,
        zero_pow (by omega : n-1 ≠ 0), zero_mul]
    have hm := vol_mono_compact (isCompact_singleton (x:=y₀)) (slice_homothety_zero (K:=K) hu s hc)
    change area (homothety K c 0) u s ≤ vol ({y₀} : Set (Perp u)) at hm
    rw [hzero] at hm
    rw [zero_pow (by omega : n-1 ≠ 0), zero_mul]
    exact hm
  · unfold area
    rw [slice_homothety_eq hr hu s hc, homothety_vol_gen (slice K u ((s-inner ℝ u c)/r)) y₀ r hr.le, perp_finrank hu]
    exact mul_le_mul_of_nonneg_left (h u _ hu) (pow_nonneg hr.le _)

end
end MelzakCylinder
