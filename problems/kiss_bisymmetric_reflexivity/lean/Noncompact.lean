module

public import Mathlib
public import problems.kiss_bisymmetric_reflexivity.lean.Compact

/-!
# Symmetric bisymmetric operations on noncompact intervals

Every noncompact interval carries a symmetric bisymmetric operation, strictly increasing in each
variable, that is reflexive on a nondegenerate subinterval but neither reflexive nor continuous.
-/

@[expose] public section

namespace BisymmetricReflexivity

open Set Filter Topology
open scoped Pointwise

/-- `X` carries an operation that is reflexive on a nondegenerate interval, but neither reflexive
nor continuous. -/
def HasBadOperation (X : Type*) [LinearOrder X] [TopologicalSpace X] : Prop :=
  ∃ F : X → X → X, IsBisym F ∧ (∃ a b, a < b ∧ ∀ x ∈ Icc a b, F x x = x) ∧
    (∃ x, F x x ≠ x) ∧ ¬Continuous fun z : X × X ↦ F z.1 z.2

lemma HasBadOperation.congr {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] (e : X ≃o Y)
    (h : HasBadOperation Y) : HasBadOperation X := by
  obtain ⟨F, hF, ⟨a, b, hab, hr⟩, ⟨x, hx⟩, hc⟩ := h
  refine ⟨fun x y ↦ e.symm (F (e x) (e y)), ⟨?_, ?_, ?_⟩, ⟨e.symm a, e.symm b, ?_, ?_⟩,
    ⟨e.symm x, ?_⟩, fun hcon ↦ hc ?_⟩
  · intro x y u v
    simp [hF.bisymm (e x)]
  · intro x y
    simp [hF.symm (e x)]
  · intro c x y h
    simpa using hF.strictMono (e c) (e.strictMono h)
  · simpa using hab
  · intro z hz
    change e.symm (F (e z) (e z)) = z
    rw [hr (e z) ⟨e.symm_apply_le.1 hz.1, e.le_symm_apply.1 hz.2⟩, e.symm_apply_apply]
  · simpa using hx
  · have h1 : Continuous fun z : Y × Y ↦ e (e.symm (F (e (e.symm z.1)) (e (e.symm z.2)))) :=
      e.continuous.comp (hcon.comp ((e.symm.continuous.comp continuous_fst).prodMk
        (e.symm.continuous.comp continuous_snd)))
    simpa using h1

lemma IsBisym.orderDual {X : Type*} [LinearOrder X] {F : X → X → X} (hF : IsBisym F) :
    IsBisym (X := Xᵒᵈ) fun x y ↦ OrderDual.toDual (F x.ofDual y.ofDual) where
  bisymm x y u v := hF.bisymm x.ofDual y.ofDual u.ofDual v.ofDual
  symm x y := hF.symm x.ofDual y.ofDual
  strictMono c _ _ h := hF.strictMono c.ofDual h

lemma HasBadOperation.dual {X : Type*} [LinearOrder X] [TopologicalSpace X]
    (h : HasBadOperation X) : HasBadOperation Xᵒᵈ := by
  obtain ⟨F, hF, ⟨a, b, hab, hr⟩, ⟨x, hx⟩, hc⟩ := h
  exact ⟨fun x y ↦ OrderDual.toDual (F x.ofDual y.ofDual), hF.orderDual,
    ⟨OrderDual.toDual b, OrderDual.toDual a, hab, fun z hz ↦ hr z.ofDual ⟨hz.2, hz.1⟩⟩,
    ⟨OrderDual.toDual x, hx⟩, hc⟩

/-- Add the integer parts and average the fractional parts. -/
noncomputable def floorOp (x y : ℝ) : ℝ := ⌊x⌋ + ⌊y⌋ + (Int.fract x + Int.fract y) / 2

lemma floor_floorOp (x y : ℝ) : ⌊floorOp x y⌋ = ⌊x⌋ + ⌊y⌋ := by
  rw [Int.floor_eq_iff, floorOp]
  push_cast
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_nonneg y, Int.fract_lt_one x,
    Int.fract_lt_one y]

lemma fract_floorOp (x y : ℝ) : Int.fract (floorOp x y) = (Int.fract x + Int.fract y) / 2 := by
  rw [Int.fract, floor_floorOp, floorOp]
  push_cast
  ring

lemma isBisym_floorOp : IsBisym floorOp where
  bisymm x y u v := by
    rw [floorOp.eq_def (floorOp x y), floorOp.eq_def (floorOp x u)]
    simp only [floor_floorOp, fract_floorOp]
    push_cast
    ring
  symm x y := by simp only [floorOp]; ring
  strictMono c x y h := by
    rcases (Int.floor_mono h.le).eq_or_lt with h1 | h1
    · have h2 : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, h1]; linarith
      simp only [floorOp, h1]
      linarith
    · have h2 : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h1
      simp only [floorOp]
      linarith [Int.fract_nonneg y, Int.fract_lt_one x]

lemma hasBadOperation_of_eq {S : Set ℝ} (hS : S = Ici 0 ∨ S = Ioi 0) : HasBadOperation S := by
  have hpos : ∀ x ∈ S, 0 ≤ x := by
    rcases hS with rfl | rfl
    · exact fun x h ↦ h
    · exact fun x h ↦ le_of_lt h
  have hmem : ∀ x, 0 < x → x ∈ S := by
    rcases hS with rfl | rfl
    · exact fun x h ↦ le_of_lt h
    · exact fun x h ↦ h
  have hclosed : ∀ x ∈ S, ∀ y ∈ S, floorOp x y ∈ S := by
    intro x hx y hy
    have h1 : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 (hpos x hx)
    have h2 : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.2 (hpos y hy)
    have h3 := Int.fract_nonneg x
    have h4 := Int.fract_nonneg y
    rcases hS with rfl | rfl
    · simp only [mem_Ici, floorOp]; positivity
    · have h5 : 0 < ⌊x⌋ + Int.fract x := by rw [Int.floor_add_fract]; exact hx
      simp only [mem_Ioi, floorOp]
      linarith
  have hconn : PreconnectedSpace S := by
    refine Subtype.preconnectedSpace ?_
    rcases hS with rfl | rfl
    · exact isPreconnected_Ici
    · exact isPreconnected_Ioi
  let F : S → S → S := fun x y ↦ ⟨floorOp x y, hclosed x x.2 y y.2⟩
  have hsmall : ∀ x : ℝ, 0 ≤ x → x < 1 → floorOp x x = x := by
    intro x h0 h1
    have : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
    simp [floorOp, Int.fract, this]
  have hhalf : floorOp (1 / 2) (1 / 2) = 1 / 2 := hsmall _ (by norm_num) (by norm_num)
  have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨F, ⟨?_, ?_, ?_⟩, ⟨⟨1 / 4, hmem _ (by norm_num)⟩, ⟨1 / 2, hmem _ (by norm_num)⟩, ?_, ?_⟩,
    ⟨⟨1, hmem _ (by norm_num)⟩, ?_⟩, fun hcon ↦ ?_⟩
  · exact fun x y u v ↦ Subtype.ext (isBisym_floorOp.bisymm x y u v)
  · exact fun x y ↦ Subtype.ext (isBisym_floorOp.symm x y)
  · exact fun c x y h ↦ isBisym_floorOp.strictMono (c : ℝ) h
  · exact Subtype.mk_lt_mk.2 (by norm_num)
  · rintro ⟨x, hx⟩ ⟨h1, h2⟩
    have h1' : (1 / 4 : ℝ) ≤ x := h1
    have h2' : x ≤ 1 / 2 := h2
    exact Subtype.ext (hsmall x (by linarith) (by linarith))
  · intro h
    have : floorOp 1 1 = 1 := congrArg Subtype.val h
    norm_num [floorOp] at this
  · let c : S := ⟨1 / 2, hmem _ (by norm_num)⟩
    have h1 : Continuous fun x : S ↦ (F x c : ℝ) :=
      continuous_subtype_val.comp (hcon.comp (continuous_id.prodMk continuous_const))
    obtain ⟨x, hx⟩ : (1 : ℝ) ∈ range fun x : S ↦ (F x c : ℝ) := by
      refine mem_range_of_exists_le_of_exists_ge h1 ⟨c, ?_⟩ ⟨⟨1, hmem _ (by norm_num)⟩, ?_⟩
      · change floorOp (1 / 2) (1 / 2) ≤ 1
        rw [hhalf]; norm_num
      · change 1 ≤ floorOp 1 (1 / 2)
        norm_num [floorOp, Int.fract, hf]
    replace hx : floorOp x (1 / 2) = 1 := hx
    rw [floorOp, show Int.fract (1 / 2 : ℝ) = 1 / 2 by rw [← Int.self_sub_floor, hf]; norm_num, hf] at hx
    have h3 := Int.fract_nonneg (x : ℝ)
    have h4 := Int.fract_lt_one (x : ℝ)
    push_cast at hx
    rcases le_or_gt ⌊(x : ℝ)⌋ 0 with h | h
    · have : (⌊(x : ℝ)⌋ : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have : (1 : ℝ) ≤ ⌊(x : ℝ)⌋ := by exact_mod_cast h
      linarith

/-- An interval without a greatest element is order isomorphic to `[0, ∞)` or `(0, ∞)`. -/
lemma exists_orderIso {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty)
    (hmax : ∀ x ∈ I, ∃ y ∈ I, x < y) :
    ∃ S : Set ℝ, (S = Ici 0 ∨ S = Ioi 0) ∧ Nonempty (I ≃o S) := by
  obtain ⟨h, hmono, hcont, hpos, hunb⟩ : ∃ h : ℝ → ℝ, StrictMonoOn h I ∧ ContinuousOn h I ∧
      (∀ x ∈ I, 0 < h x) ∧ ∀ M, ∃ x ∈ I, M < h x := by
    by_cases hb : BddAbove I
    · have hlt : ∀ x ∈ I, x < sSup I := fun x hx ↦
        let ⟨y, hy, hxy⟩ := hmax x hx
        hxy.trans_le (le_csSup hb hy)
      refine ⟨fun x ↦ (sSup I - x)⁻¹, ?_, ?_, ?_, ?_⟩
      · intro x _ y hy hxy
        exact inv_strictAnti₀ (sub_pos.2 (hlt y hy)) (by linarith)
      · exact (continuousOn_const.sub continuousOn_id).inv₀ fun x hx ↦ (sub_pos.2 (hlt x hx)).ne'
      · exact fun x hx ↦ inv_pos.2 (sub_pos.2 (hlt x hx))
      · intro M
        have hM : 0 < (max M 1)⁻¹ := by positivity
        obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup I) hM)
        refine ⟨x, hx, (le_max_left M 1).trans_lt ?_⟩
        rw [lt_inv_comm₀ (by positivity) (sub_pos.2 (hlt x hx))]
        linarith
    · refine ⟨Real.exp, Real.exp_strictMono.strictMonoOn I, Real.continuous_exp.continuousOn,
        fun x _ ↦ Real.exp_pos x, fun M ↦ ?_⟩
      obtain ⟨x, hx, hx'⟩ := not_bddAbove_iff.1 hb M
      exact ⟨x, hx, by linarith [Real.add_one_le_exp x]⟩
  set J := h '' I with hJ
  have hJc : J.OrdConnected := (hI.isPreconnected.image h hcont).ordConnected
  have hJn : J.Nonempty := hne.image h
  have hJb : BddBelow J := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (hpos x hx).le⟩
  set c := sInf J with hc
  have hgt : ∀ z, c < z → z ∈ J := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt hJn hz
    obtain ⟨x, hx, hzx⟩ := hunb z
    exact hJc.out hy ⟨x, hx, rfl⟩ ⟨hyz.le, hzx.le⟩
  have hgmono : StrictMonoOn (fun x ↦ h x - c) I := fun x hx y hy hxy ↦
    sub_lt_sub_right (hmono hx hy hxy) c
  refine ⟨(fun x ↦ h x - c) '' I, ?_, ⟨hgmono.orderIso _ _⟩⟩
  by_cases hcJ : c ∈ J
  · left
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sub_nonneg.2 (csInf_le hJb ⟨x, hx, rfl⟩)
    · intro hz
      obtain ⟨x, hx, hxz⟩ : z + c ∈ J := by
        rcases (show (0 : ℝ) ≤ z from hz).eq_or_lt with h0 | h0
        · rwa [← h0, zero_add]
        · exact hgt _ (by linarith)
      exact ⟨x, hx, by simp [hxz]⟩
  · right
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine sub_pos.2 ((csInf_le hJb ⟨x, hx, rfl⟩).lt_of_ne fun h ↦ hcJ ?_)
      rw [hc, h]; exact ⟨x, hx, rfl⟩
    · intro hz
      obtain ⟨x, hx, hxz⟩ : z + c ∈ J := hgt _ (by linarith [show (0 : ℝ) < z from hz])
      exact ⟨x, hx, by simp [hxz]⟩

lemma hasBadOperation_of_no_max {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty)
    (hmax : ∀ x ∈ I, ∃ y ∈ I, x < y) : HasBadOperation I := by
  obtain ⟨S, hS, ⟨e⟩⟩ := exists_orderIso hI hne hmax
  have : S.OrdConnected := by
    rcases hS with rfl | rfl
    · exact ordConnected_Ici
    · exact ordConnected_Ioi
  exact (hasBadOperation_of_eq hS).congr e

theorem hasBadOperation_of_not_isCompact {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty)
    (hc : ¬IsCompact I) : HasBadOperation I := by
  by_cases hmax : ∀ x ∈ I, ∃ y ∈ I, x < y
  · exact hasBadOperation_of_no_max hI hne hmax
  by_cases hmin : ∀ x ∈ I, ∃ y ∈ I, y < x
  · have hI' : (-I).OrdConnected := ⟨fun x hx y hy z hz ↦
      hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
    have h1 : HasBadOperation (-I : Set ℝ) := by
      refine hasBadOperation_of_no_max hI' hne.neg fun x hx ↦ ?_
      obtain ⟨y, hy, hxy⟩ := hmin (-x) hx
      exact ⟨-y, by simpa using hy, by linarith⟩
    let e : I ≃o (-I : Set ℝ)ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨-x, by simp⟩
        invFun := fun x ↦ ⟨-(x.ofDual : ℝ), x.ofDual.2⟩
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp
        map_rel_iff' := by
          intro x y
          change -(y : ℝ) ≤ -(x : ℝ) ↔ (x : ℝ) ≤ y
          exact neg_le_neg_iff }
    exact h1.dual.congr e
  · push Not at hmax hmin
    obtain ⟨b, hb, hb'⟩ := hmax
    obtain ⟨a, ha, ha'⟩ := hmin
    refine absurd ?_ hc
    rw [show I = Icc a b from Subset.antisymm (fun x hx ↦ ⟨ha' x hx, hb' x hx⟩) (hI.out ha hb)]
    exact isCompact_Icc

end BisymmetricReflexivity
