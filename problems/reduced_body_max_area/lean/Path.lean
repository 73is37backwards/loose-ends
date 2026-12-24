module

public import problems.reduced_body_max_area.lean.Chords

@[expose] public section

open Real Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody

/-- Contribution of an interval of directions to four times the area. -/
noncomputable def cost (K : Set Plane) (o : Plane) (s t : ℝ) : ℝ :=
  2 * tan ((t - s) / 2) - loss (dd K o s) (dd K o t) (t - s)

/-- Consecutive directions of a partition: close to each other, or the ends of a gap. -/
def Step (K : Set Plane) (δ s t : ℝ) : Prop :=
  s < t ∧ Unit1 K s ∧ Unit1 K t ∧ t < s + π ∧ (t ≤ s + δ ∨ ∃ σ, IsGap K s t σ)

/-- A partition of `[s, t]` with total contribution `c`. -/
inductive Path (K : Set Plane) (o : Plane) (δ : ℝ) (s : ℝ) : ℝ → ℝ → Prop
  | refl : Path K o δ s s 0
  | step {t r c : ℝ} : Path K o δ s t c → Step K δ t r → Path K o δ s r (c + cost K o t r)

theorem Path.trans {K : Set Plane} {o : Plane} {δ s t r c c' : ℝ} (h : Path K o δ s t c)
    (h' : Path K o δ t r c') : Path K o δ s r (c + c') := by
  induction h' with
  | refl => simpa using h
  | step _ h2 ih => rw [← add_assoc]; exact ih.step h2

theorem Path.le {K : Set Plane} {o : Plane} {δ s t c : ℝ} (h : Path K o δ s t c) : s ≤ t := by
  induction h with
  | refl => exact le_rfl
  | step _ h2 ih => linarith [h2.1]

theorem isClosed_unit1 {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    IsClosed {t | Unit1 K t} := by
  have := continuous_h hK hne
  exact isClosed_eq (by fun_prop) continuous_const

theorem Red.exists_path {K : Set Plane} (H : Red K) (o : Plane) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : Unit1 K t) (n : ℕ) : ∀ s, Unit1 K s → s ≤ t → t < s + π → t - s ≤ n * δ →
    ∃ c, Path K o δ s t c := by
  induction n with
  | zero =>
    intro s hs hst hsp hn
    have : s = t := by simp at hn; linarith
    subst this; exact ⟨0, .refl⟩
  | succ n ih =>
    intro s hs hst hsp hn
    push_cast at hn
    rcases hst.eq_or_lt with rfl | hst'
    · exact ⟨0, .refl⟩
    rcases le_or_gt t (s + δ) with h1 | h1
    · exact ⟨_, Path.refl.step ⟨hst', hs, ht, hsp, Or.inl h1⟩⟩
    have hcl := isClosed_unit1 H.comp H.ne
    obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := (isCompact_Icc.inter_right hcl).exists_isLeast
      (s := Icc (s + δ) t ∩ {t | Unit1 K t}) ⟨t, ⟨h1.le, le_rfl⟩, ht⟩
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest
      (s := Icc s (s + δ) ∩ {t | Unit1 K t}) ⟨s, ⟨le_rfl, by linarith⟩, hs⟩
    obtain ⟨x, hx⟩ := ih c hc2 hc1.2 (by linarith [hc1.1]) (by linarith [hc1.1])
    have key : ∃ y, Path K o δ s c y := by
      rcases hc1.1.eq_or_lt with h2 | h2
      · exact ⟨_, Path.refl.step ⟨by linarith, hs, hc2, by linarith, Or.inl h2.symm.le⟩⟩
      have h3 : r < c := by linarith [hr1.2]
      have hM : ∀ x ∈ Ioo r c, ¬ Unit1 K x := by
        intro x hx hU
        rcases le_total x (s + δ) with h | h
        · linarith [hr3 ⟨⟨by linarith [hx.1, hr1.1], h⟩, hU⟩, hx.1]
        · linarith [hc3 ⟨⟨h, by linarith [hx.2, hc1.2]⟩, hU⟩, hx.2]
      have h4 : c < r + π := by linarith [hc1.2, hr1.1]
      have h5 : Step K δ r c := ⟨h3, hr2, hc2, h4, Or.inr (by
        rcases H.isGap h3 h4.le hr2 hc2 hM with h | h <;> exact ⟨_, h⟩)⟩
      rcases hr1.1.eq_or_lt with h6 | h6
      · subst h6; exact ⟨_, Path.refl.step h5⟩
      · exact ⟨_, (Path.refl.step ⟨h6, hs, hr2, by linarith [hr1.2], Or.inl hr1.2⟩).step h5⟩
    obtain ⟨y, hy⟩ := key
    exact ⟨_, hy.trans hx⟩

theorem Red.exists_path' {K : Set Plane} (H : Red K) (o : Plane) {δ : ℝ} (hδ : 0 < δ)
    {s t : ℝ} (hs : Unit1 K s) (ht : Unit1 K t) (h1 : s ≤ t) (h2 : t < s + π) :
    ∃ c, Path K o δ s t c := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / δ)
  exact H.exists_path o hδ ht n s hs h1 h2 (by rwa [div_le_iff₀ hδ] at hn)

theorem Path.seq {K : Set Plane} {o : Plane} {δ s t c : ℝ} (h : Path K o δ s t c) :
    ∃ n, ∃ f : ℕ → ℝ, f 0 = s ∧ f n = t ∧ (∀ i < n, Step K δ (f i) (f (i + 1))) ∧
      c = ∑ i ∈ Finset.range n, cost K o (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => s, rfl, rfl, by simp, by simp⟩
  | @step t r c _ h2 ih =>
    obtain ⟨n, f, h0, hn, hs, hc⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else r, by simp [h0], by simp, ?_, ?_⟩
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | h
      · simpa [hn] using h2
      · simpa [h.le, Nat.succ_le_iff.mpr h] using hs i h
    · rw [Finset.sum_range_succ, hc]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have h := Finset.mem_range.mp hi
        simp [h.le, Nat.succ_le_iff.mpr h]
      · simp [hn]

theorem Unit1.add_nat {K : Set Plane} {t : ℝ} (h : Unit1 K t) (n : ℕ) : Unit1 K (t + n * π) := by
  induction n with
  | zero => simpa using h
  | succ n ih => have := ih.pi; push_cast; rwa [add_mul, one_mul, ← add_assoc]

/-- The area is bounded by the total contribution of a partition of a half turn. -/
theorem Path.area {K : Set Plane} (hK : IsCompact K) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    {o : Plane} (ho : o ∈ K) {δ a c : ℝ} (h : Path K o δ a (a + π) c) :
    volume K ≤ ENNReal.ofReal (1 / 4 * c) := by
  obtain ⟨n, f, h0, hn, hs, rfl⟩ := h.seq
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := pi_pos; rw [h0] at hn; linarith
    · exact h
  set θ : ℕ → ℝ := fun i => f (i % n) + (i / n : ℕ) * π with hθ
  have e0 : ∀ i ≤ n, θ i = f i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | h
    · simp only [hθ, Nat.mod_self, Nat.div_self hn0, h0, hn]; simp
    · simp only [hθ, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
  have eper : ∀ i, θ (i + n) = θ i + π := by
    intro i
    simp only [hθ, Nat.add_mod_right, Nat.add_div_right _ hn0]; push_cast; ring
  have emul : ∀ q i, θ (i + q * n) = θ i + q * π := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro i; rw [show i + (q + 1) * n = (i + q * n) + n by ring, eper, ih]; push_cast; ring
  have estep : ∀ i, ∃ j < n, ∃ q : ℕ, θ i = f j + q * π ∧ θ (i + 1) = f (j + 1) + q * π := by
    intro i
    have hj := Nat.mod_lt i hn0
    have hi : i = i % n + i / n * n := by rw [mul_comm]; exact (Nat.mod_add_div i n).symm
    refine ⟨i % n, hj, i / n, rfl, ?_⟩
    nth_rw 1 [hi]
    rw [show i % n + i / n * n + 1 = (i % n + 1) + i / n * n by ring, emul, e0 _ hj]
  have D : Dirs n θ := by
    refine ⟨hn0, ?_, ?_, eper⟩
    · intro i; obtain ⟨j, hj, q, h1, h2⟩ := estep i; rw [h1, h2]; linarith [(hs j hj).1]
    · intro i; obtain ⟨j, hj, q, h1, h2⟩ := estep i; rw [h1, h2]; linarith [(hs j hj).2.2.2.1]
  have hU : ∀ i, Unit1 K (θ i) := by
    intro i; obtain ⟨j, hj, q, h1, h2⟩ := estep i; rw [h1]; exact (hs j hj).2.1.add_nat q
  refine (area_le hK hc hint ho D hU).trans (le_of_eq ?_)
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  rw [e0 j h.le, e0 (j + 1) h]; rfl

end ReducedBody
