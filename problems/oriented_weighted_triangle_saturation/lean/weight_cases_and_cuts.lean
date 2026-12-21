module

public import problems.oriented_weighted_triangle_saturation.lean.overlap_rotation

@[expose] public section

namespace OrientedBlowup

theorem triangleRotate_zero : ∀ i, triangleRotate 0 i = i := by decide +kernel

theorem triangleRotate_spare :
    ∀ d i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ triangleRotate d k ≠ j := by decide +kernel

def TriangleWeightBalance (w : Fin 3 → ℕ) (d i j : Fin 3) (t : ℕ) : Prop :=
  ∀ k, w k + (if triangleRotate d k = j then t else 0) =
    w (triangleRotate d k) + (if k = i then t else 0)

namespace TriangleWeightBalance

variable {w : Fin 3 → ℕ} {d i j k : Fin 3} {t : ℕ}

theorem unchanged (h : TriangleWeightBalance w d i j t)
    (hi : k ≠ i) (hj : triangleRotate d k ≠ j) : w k = w (triangleRotate d k) := by
  simpa only [hi, hj, ite_false, Nat.add_zero] using h k

theorem departing (h : TriangleWeightBalance w d i j t)
    (hd : w (triangleRotate d k) < w k) :
    k = i ∧ triangleRotate d k ≠ j ∧ w k = w (triangleRotate d k) + t := by
  have he := h k
  split_ifs at he <;> omega

theorem entering (h : TriangleWeightBalance w d i j t)
    (hd : w k < w (triangleRotate d k)) :
    k ≠ i ∧ triangleRotate d k = j ∧ w (triangleRotate d k) = w k + t := by
  have he := h k
  split_ifs at he <;> omega

theorem repeated_weights_of_nonzero (h : TriangleWeightBalance w d i j t)
    (hd : d ≠ 0) : ∃ k l, k ≠ l ∧ w k = w l := by
  obtain ⟨k, hi, hj⟩ := triangleRotate_spare d i j
  exact ⟨k, triangleRotate d k, (triangleRotate_nonzero_ne_self d k hd).symm, h.unchanged hi hj⟩

theorem rotation_zero_of_injective (h : TriangleWeightBalance w d i j t)
    (hw : Function.Injective w) : d = 0 := by
  by_contra hd
  obtain ⟨k, l, hn, he⟩ := h.repeated_weights_of_nonzero hd
  exact hn (hw he)

theorem same_replacement_class_of_rotation_zero (h : TriangleWeightBalance w d i j t)
    (hd : d = 0) (ht : 0 < t) : i = j := by
  subst d
  by_contra hij
  have he := h i
  simp only [triangleRotate_zero, hij, ite_false, ite_true, Nat.add_zero] at he
  omega

end TriangleWeightBalance

end OrientedBlowup


namespace OrientedBlowup

theorem triangleRotate_reaches_in_two :
    ∀ d a b : Fin 3, d ≠ 0 → a ≠ b →
      triangleRotate d a = b ∨ triangleRotate d (triangleRotate d a) = b := by decide +kernel

namespace TriangleWeightBalance

variable {w : Fin 3 → ℕ} {d i j : Fin 3} {t s u : ℕ}

theorem distinct_case (h : TriangleWeightBalance w d i j t)
    (hw : Function.Injective w) (ht : 0 < t) : d = 0 ∧ i = j := by
  have hd := h.rotation_zero_of_injective hw
  exact ⟨hd, h.same_replacement_class_of_rotation_zero hd ht⟩

theorem equal_case (h : TriangleWeightBalance w d i j t)
    (hw : ∀ k, w k = s) (ht : 0 < t) : triangleRotate d i = j := by
  by_contra hn
  have he := h i
  simp only [hw, hn, ite_false, ite_true, Nat.add_zero] at he
  omega

theorem drop_exists (hval : ∀ k, w k = u ∨ w k = s) (hu : u < s)
    (hd : d ≠ 0) {a b : Fin 3} (ha : w a = s) (hb : w b = u) :
    ∃ k, w k = s ∧ w (triangleRotate d k) = u := by
  have hab : a ≠ b := fun e => (ne_of_lt hu) (hb.symm.trans ((congrArg w e).symm.trans ha))
  rcases triangleRotate_reaches_in_two d a b hd hab with e | e
  · exact ⟨a, ha, e.symm ▸ hb⟩
  · rcases hval (triangleRotate d a) with h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨triangleRotate d a, h, e.symm ▸ hb⟩

theorem rise_exists (hval : ∀ k, w k = u ∨ w k = s) (hu : u < s)
    (hd : d ≠ 0) {a b : Fin 3} (ha : w a = s) (hb : w b = u) :
    ∃ k, w k = u ∧ w (triangleRotate d k) = s := by
  have hab : b ≠ a := fun e => (ne_of_lt hu) (hb.symm.trans ((congrArg w e).trans ha))
  rcases triangleRotate_reaches_in_two d b a hd hab with e | e
  · exact ⟨b, hb, e.symm ▸ ha⟩
  · rcases hval (triangleRotate d b) with h | h
    · exact ⟨triangleRotate d b, h, e.symm ▸ ha⟩
    · exact ⟨b, hb, h⟩

/-- With both weight values represented, a nonzero rotation sends a large
departing class to a small one, and a small source class to the large entering
class. The common loss/gain is exactly the weight difference. -/
theorem two_values_nonzero (h : TriangleWeightBalance w d i j t)
    (hval : ∀ k, w k = u ∨ w k = s) (hu : u < s) (hd : d ≠ 0)
    {a b : Fin 3} (ha : w a = s) (hb : w b = u) :
    w i = s ∧ w (triangleRotate d i) = u ∧ w j = s ∧ t = s-u ∧
      ∃ k, triangleRotate d k = j ∧ w k = u := by
  obtain ⟨k, hk, hkr⟩ := drop_exists (d := d) hval hu hd ha hb
  obtain ⟨ki, _, he⟩ := h.departing (by rw [hk, hkr]; exact hu)
  obtain ⟨l, hl, hlr⟩ := rise_exists (d := d) hval hu hd ha hb
  obtain ⟨_, lj, _⟩ := h.entering (by rw [hl, hlr]; exact hu)
  exact ⟨ki ▸ hk, ki ▸ hkr, lj ▸ hlr, by omega, l, lj, hl⟩

theorem two_high_case (h : TriangleWeightBalance w d i j t) (hu : u < s)
    {lo : Fin 3} (hw : ∀ k, w k = if k = lo then u else s) (hd : d ≠ 0) :
    i ≠ lo ∧ triangleRotate d i = lo ∧ j ≠ lo ∧ t = s-u :=
  by
    obtain ⟨a, ha⟩ := exists_ne lo
    have vals k : w k = u ∨ w k = s := by
      rw [hw k]
      split_ifs <;> simp
    have ha' : w a = s := by rw [hw a]; simp [ha]
    have hlo : w lo = u := by rw [hw lo]; simp
    obtain ⟨hi, hir, hj, ht, _⟩ := h.two_values_nonzero vals hu hd ha' hlo
    refine ⟨?_, ?_, ?_, ht⟩
    · intro e
      rw [e, hlo] at hi
      omega
    · by_contra e
      rw [hw (triangleRotate d i)] at hir
      simp only [e, ite_false] at hir
      omega
    · intro e
      rw [e, hlo] at hj
      omega

theorem two_low_case (h : TriangleWeightBalance w d i j t) (hu : u < s)
    {hi : Fin 3} (hw : ∀ k, w k = if k = hi then s else u) (hd : d ≠ 0) :
    i = hi ∧ triangleRotate d i ≠ hi ∧ j = hi ∧ t = s-u :=
  by
    obtain ⟨b, hb⟩ := exists_ne hi
    have vals k : w k = u ∨ w k = s := by
      rw [hw k]
      split_ifs <;> simp
    have hhi : w hi = s := by rw [hw hi]; simp
    have hb' : w b = u := by rw [hw b]; simp [hb]
    obtain ⟨hh, hir, hj, ht, _⟩ := h.two_values_nonzero vals hu hd hhi hb'
    refine ⟨?_, ?_, ?_, ht⟩
    · by_contra e
      rw [hw i] at hh
      simp only [e, ite_false] at hh
      omega
    · intro e
      rw [e, hhi] at hir
      omega
    · by_contra e
      rw [hw j] at hj
      simp only [e, ite_false] at hj
      omega

end TriangleWeightBalance

variable {V : Type*} [DecidableEq V] {A : V → V → Prop}

/-- Two complete directed cuts spanning the same set have nested source
sides. An incomparable pair of source sides would force opposite arcs. -/
theorem directed_cut_nested (hA : Oriented A)
    {L R L' R' : Finset V} (cover : L ∪ R = L' ∪ R')
    (cut : ∀ x ∈ L, ∀ y ∈ R, A x y)
    (cut' : ∀ x ∈ L', ∀ y ∈ R', A x y) :
    L ⊆ L' ∨ L' ⊆ L := by
  classical
  by_cases h : L ⊆ L'
  · exact Or.inl h
  · right
    intro y hy
    by_contra hn
    have ex : ∃ x ∈ L, x ∉ L' := by
      by_contra e
      push Not at e
      exact h e
    obtain ⟨x, hx, hx'⟩ := ex
    have hxR' : x ∈ R' :=
      (Finset.mem_union.mp (cover ▸ Finset.mem_union_left R hx)).resolve_left hx'
    have hyR : y ∈ R :=
      (Finset.mem_union.mp (cover.symm ▸ Finset.mem_union_left R' hy)).resolve_left hn
    exact hA.2 x y (cut x hx y hyR) (cut' y hy x hxR')

theorem directed_cut_rigid (hA : Oriented A)
    {L R L' R' : Finset V} (cover : L ∪ R = L' ∪ R')
    (cut : ∀ x ∈ L, ∀ y ∈ R, A x y)
    (cut' : ∀ x ∈ L', ∀ y ∈ R', A x y)
    (cards : L.card = L'.card) : L = L' ∧ R = R' := by
  classical
  have left : L = L' := by
    rcases directed_cut_nested hA cover cut cut' with h | h
    · exact Finset.eq_of_subset_of_card_le h cards.ge
    · exact (Finset.eq_of_subset_of_card_le h cards.le).symm
  subst L'
  have remove {B : Finset V} (cb : ∀ x ∈ L, ∀ y ∈ B, A x y) : (L ∪ B) \ L = B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun ⟨h, h'⟩ => h.resolve_left h'
    · exact fun h => ⟨Or.inr h, fun hx => hA.1 x (cb x hx x h)⟩
  exact ⟨rfl, (remove cut).symm.trans ((congrArg (fun S => S \ L) cover).trans (remove cut'))⟩

end OrientedBlowup


