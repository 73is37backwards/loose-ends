module

public import Mathlib
public import problems.kiss_bisymmetric_reflexivity.lean.Compact
public import problems.kiss_bisymmetric_reflexivity.lean.Noncompact
public import problems.kiss_bisymmetric_reflexivity.lean.Dense

/-!
# Kiss's questions on local reflexivity of bisymmetric operations

Answers to Questions 6.4, 6.5 and 6.6 of G. Kiss, *On noncontinuous bisymmetric strictly monotone
operations*, arXiv:2601.16247v3.
-/

@[expose] public section

namespace BisymmetricReflexivity

open Set Filter Topology

/-- On a compact interval, two reflexive points force reflexivity and continuity. -/
theorem reflexive_and_continuous_of_isCompact {I : Set ℝ} (hI : I.OrdConnected)
    (hc : IsCompact I) {F : I → I → I} (hF : IsBisym F) {p q : I} (hpq : p < q)
    (hp : F p p = p) (hq : F q q = q) :
    (∀ x, F x x = x) ∧ Continuous fun z : I × I ↦ F z.1 z.2 := by
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b : ℝ, a ≤ b ∧ I = Icc a b := by
    have hne : I.Nonempty := ⟨p, p.2⟩
    exact ⟨sInf I, sSup I, csInf_le_csSup hne hc.bddBelow hc.bddAbove, Subset.antisymm
      (fun x hx ↦ ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩)
      (hI.out (hc.sInf_mem hne) (hc.sSup_mem hne))⟩
  have : Fact (a ≤ b) := ⟨hab⟩
  exact ⟨hF.reflexive hp hq hpq, hF.continuous hp hq hpq⟩

/-- On every noncompact interval, some operation is reflexive on a nondegenerate subinterval, but
is neither reflexive nor continuous. -/
theorem exists_of_not_isCompact {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty)
    (hc : ¬IsCompact I) : ∃ F : I → I → I, IsBisym F ∧
      (∃ a b, a < b ∧ ∀ x ∈ Icc a b, F x x = x) ∧ (∃ x, F x x ≠ x) ∧
      ¬Continuous fun z : I × I ↦ F z.1 z.2 :=
  hasBadOperation_of_not_isCompact hI hne hc

/-- The explicit example on the line and, as it maps `[0, ∞)` to itself, on `[0, ∞)`. -/
theorem floorOp_spec : IsBisym floorOp ∧ (∀ x, floorOp x x = x ↔ x ∈ Ico 0 1) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ floorOp x y) ∧
    ¬ContinuousWithinAt (fun x ↦ floorOp x (1 / 2)) (Ici 0) 1 := by
  refine ⟨isBisym_floorOp, fun x ↦ ?_, fun x y hx hy ↦ ?_, fun hcon ↦ ?_⟩
  · have h1 := Int.floor_add_fract x
    rw [← Int.floor_eq_zero_iff, floorOp]
    constructor
    · intro h
      have : (⌊x⌋ : ℝ) = 0 := by linarith
      exact_mod_cast this
    · intro h
      rw [h] at h1 ⊢
      push_cast at h1 ⊢
      linarith
  · have h1 : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.2 hx
    have h2 : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_nonneg.2 hy
    have h3 := Int.fract_nonneg x
    have h4 := Int.fract_nonneg y
    rw [floorOp]
    positivity
  · have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
    have hr : Int.fract (1 / 2 : ℝ) = 1 / 2 := by rw [← Int.self_sub_floor, hf]; norm_num
    have h1 : floorOp 1 (1 / 2) = 5 / 4 := by rw [floorOp, hf, hr]; norm_num
    have h2 : Tendsto (fun x ↦ floorOp x (1 / 2)) (𝓝[<] 1) (𝓝 (floorOp 1 (1 / 2))) := by
      have h3 : 𝓝[<] (1 : ℝ) ≤ 𝓝[Ici 0] 1 :=
        nhdsWithin_le_iff.2 (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds one_pos))
      exact hcon.mono_left h3
    obtain ⟨x, hx, hx0, hx1⟩ := ((h2.eventually (lt_mem_nhds (show (1 : ℝ) < _ by
      rw [h1]; norm_num))).and (Ioo_mem_nhdsLT one_pos)).exists
    have h4 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hx0.le, hx1⟩
    rw [floorOp, hf, hr, h4] at hx
    push_cast at hx
    linarith [Int.fract_lt_one x]

/-- **Question 6.4.** Two reflexive points force continuity on the whole interval if and only if
the interval is compact. -/
theorem continuous_iff_isCompact {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    (∀ F : I → I → I, IsBisym F → ∀ a b, a < b → F a a = a → F b b = b →
      Continuous fun z : I × I ↦ F z.1 z.2) ↔ IsCompact I := by
  refine ⟨fun h ↦ ?_, fun hc F hF a b hab ha hb ↦
    (reflexive_and_continuous_of_isCompact hI hc hF hab ha hb).2⟩
  by_contra hc
  obtain ⟨F, hF, ⟨a, b, hab, hr⟩, -, hd⟩ := hasBadOperation_of_not_isCompact hI hne hc
  exact hd (h F hF a b hab (hr a ⟨le_rfl, hab.le⟩) (hr b ⟨hab.le, le_rfl⟩))

/-- **Question 6.5.** Reflexivity on a nondegenerate subinterval propagates to the whole interval
if and only if the interval is compact. -/
theorem reflexive_iff_isCompact {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    (∀ F : I → I → I, IsBisym F → ∀ a b, a < b → (∀ x ∈ Icc a b, F x x = x) →
      ∀ x, F x x = x) ↔ IsCompact I := by
  refine ⟨fun h ↦ ?_, fun hc F hF a b hab hr ↦
    (reflexive_and_continuous_of_isCompact hI hc hF hab (hr a ⟨le_rfl, hab.le⟩)
      (hr b ⟨hab.le, le_rfl⟩)).1⟩
  by_contra hc
  obtain ⟨F, hF, ⟨a, b, hab, hr⟩, ⟨x, hx⟩, -⟩ := hasBadOperation_of_not_isCompact hI hne hc
  exact hx (h F hF a b hab hr x)

/-- **Question 6.6.** An associative, symmetric, bisymmetric operation on the line, strictly
increasing in each variable, whose only reflexive point is the interior point `0`, and whose
section at each non-integer is discontinuous on a dense set. It is not continuous at `(0, 0)`. -/
theorem exists_associative_one_point_reflexive : ∃ F : ℝ → ℝ → ℝ, IsBisym F ∧
    (∀ x y z, F (F x y) z = F x (F y z)) ∧ (∀ x, F 0 x = x) ∧ (∀ x, F x x = x ↔ x = 0) ∧
    (∀ y : ℝ, (∀ n : ℤ, y ≠ n) → Dense {x | ¬ContinuousAt (fun x ↦ F x y) x}) ∧
    ¬ContinuousAt (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, 0) ∧
    ∀ U : Set (ℝ × ℝ), IsOpen U → U.Nonempty → ¬ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) U := by
  have hsec : ∀ y : ℝ, (∀ n : ℤ, y ≠ n) → ∀ a b, a < b →
      ∃ x ∈ Ioo a b, ¬ContinuousAt (fun x ↦ codeOp x y) x := fun y hy a b hab ↦ by
    refine exists_not_continuousAt (fun h ↦ hy ⌊y⌋ ?_) hab
    linarith [Int.self_sub_floor y]
  refine ⟨codeOp, isBisym_codeOp, fun x y z ↦ ?_, fun x ↦ ?_, fun x ↦ ⟨fun h ↦ ?_, ?_⟩,
    fun y hy ↦ ?_, not_continuousAt_zero, fun U hU ⟨⟨x, y⟩, hxy⟩ hcon ↦ ?_⟩
  · exact code_strictMono.injective (by simp only [code_codeOp]; abel)
  · exact code_strictMono.injective (by rw [code_codeOp, code_zero, zero_add])
  · have h1 := congrArg code h
    rw [code_codeOp, add_eq_left, ← code_zero] at h1
    exact code_strictMono.injective h1
  · rintro rfl
    exact code_strictMono.injective (by rw [code_codeOp, code_zero, zero_add])
  · exact dense_of_exists_between fun a b hab ↦
      let ⟨x, hx, hx'⟩ := hsec y hy a b hab
      ⟨x, hx', hx⟩
  · obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := isOpen_prod_iff.1 hU x y hxy
    obtain ⟨a, b, hab, hsub⟩ := (hV.mem_nhds hxV) |> mem_nhds_iff_exists_Ioo_subset.1
    obtain ⟨c, d, hcd, hsub'⟩ := (hW.mem_nhds hyW) |> mem_nhds_iff_exists_Ioo_subset.1
    obtain ⟨y', hy', hcy, hyd⟩ := exists_irrational_btwn (hcd.1.trans hcd.2)
    obtain ⟨x', hx', hx''⟩ := hsec y' (fun n h ↦ hy' ⟨n, by simp [h]⟩) a b (hab.1.trans hab.2)
    refine hx'' ?_
    have h1 : (x', y') ∈ U := hVW ⟨hsub hx', hsub' ⟨hcy, hyd⟩⟩
    exact ContinuousAt.comp (f := fun x ↦ (x, y')) (g := fun z : ℝ × ℝ ↦ codeOp z.1 z.2)
      (hcon.continuousAt (hU.mem_nhds h1)) (by fun_prop)

end BisymmetricReflexivity
