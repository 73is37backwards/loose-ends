module

public import problems.reduced_body_max_area.lean.Gap

@[expose] public section

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace ReducedBody

/-- Reflection in the horizontal axis. -/
def refl : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp

@[simp] theorem refl_zero (x : Plane) : refl x 0 = x 0 := by simp [refl]
@[simp] theorem refl_one (x : Plane) : refl x 1 = -x 1 := by simp [refl]

theorem refl_refl (x : Plane) : refl (refl x) = x := by ext i; fin_cases i <;> simp

theorem refl_inner (x : Plane) (t : ℝ) : ⟪refl x, u t⟫ = ⟪x, u (-t)⟫ := by
  rw [inner_u, inner_u]; simp

theorem refl_image_image (K : Set Plane) : refl '' (refl '' K) = K := by
  rw [image_image]; simp [refl_refl]

theorem h_refl (K : Set Plane) (t : ℝ) : h (refl '' K) t = h K (-t) := by
  rw [h, h, image_image]; simp only [refl_inner]

theorem continuous_refl : Continuous refl := LinearMap.continuous_of_finiteDimensional _

theorem supp_refl {K : Set Plane} {t : ℝ} {x : Plane} :
    Supp (refl '' K) t (refl x) ↔ Supp K (-t) x := by
  unfold Supp
  rw [refl_inner, h_refl]
  constructor
  · rintro ⟨⟨y, hy, he⟩, h⟩
    have : y = x := by rw [← refl_refl y, he, refl_refl]
    exact ⟨this ▸ hy, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1, rfl⟩, h2⟩

theorem h_neg_add_pi (K : Set Plane) (t : ℝ) : h K (-(t + π)) = h K (-t + π) := by
  rw [← h_two_pi K (-(t + π))]; congr 1; ring

theorem unit1_refl {K : Set Plane} {t : ℝ} : Unit1 (refl '' K) t ↔ Unit1 K (-t) := by
  unfold Unit1; rw [h_refl, h_refl, h_neg_add_pi]

theorem single_refl {K : Set Plane} {t : ℝ} {x : Plane} :
    Single (refl '' K) t (refl x) ↔ Single K (-t) x := by
  constructor
  · intro H y hy
    have := H (refl y) (supp_refl.mpr hy)
    rw [← refl_refl y, this, refl_refl]
  · intro H y hy
    rw [← refl_refl y] at hy ⊢
    rw [H _ (supp_refl.mp hy)]

theorem cut_refl (K : Set Plane) (f e : ℝ) : cut (refl '' K) f e = refl '' cut K (-f) e := by
  ext x
  simp only [cut, mem_inter_iff, mem_image, mem_ofPred_eq, h_refl]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, by rwa [refl_inner] at h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rwa [refl_inner]⟩

theorem Red.refl {K : Set Plane} (H : Red K) : Red (refl '' K) where
  comp := H.comp.image continuous_refl
  conv := H.conv.linear_image _
  ne := H.ne.image _
  one_le t := by rw [h_refl, h_refl, h_neg_add_pi]; exact H.one_le _
  red L h1 h2 h3 h4 h5 := by
    obtain ⟨t, ht⟩ := H.red (ReducedBody.refl '' L) (h1.image continuous_refl) (h2.linear_image _)
      (h3.image _) (by rw [← refl_image_image K]; exact image_mono h4)
      (fun he => h5 (by rw [← he, refl_image_image]))
    refine ⟨-t, ?_⟩
    rw [h_refl, h_refl] at ht
    rw [← h_neg_add_pi]; exact ht

namespace Red
variable {K : Set Plane} (H : Red K)
include H

theorem start' {a c : ℝ} (hac : a < c) (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) :
    ∃ P, ∃ t₁ ∈ Ioo a c, Supp K c P ∧ Supp K t₁ P := by
  obtain ⟨P, t, ht, h1, h2⟩ := H.refl.start (a := -c) (c := -a) (by linarith) (by
    intro t ht; rw [unit1_refl]; exact hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [← refl_refl P, supp_refl] at h1 h2
  rw [neg_neg] at h1
  exact ⟨_, -t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h1, h2⟩

theorem not_single_single' {a c : ℝ} (hac : a < c) (hc : c ≤ a + π) (hU : Unit1 K c)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) {P Q : Plane} (hP : Single K c P)
    (hQ : Single K (c + π) Q) : False := by
  refine H.refl.not_single_single (a := -c) (c := -a) (P := ReducedBody.refl P)
    (Q := ReducedBody.refl Q) (by linarith) (by linarith) (by rwa [unit1_refl, neg_neg]) ?_ ?_ ?_
  · intro t ht; rw [unit1_refl]; exact hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [single_refl, neg_neg]; exact hP
  · rw [single_refl, show -(-c + π) = c - π by ring]
    intro y hy
    refine hQ y ?_
    have := hy.two_pi; rwa [show c - π + 2 * π = c + π by ring] at this

theorem single_or' {a c t₁ : ℝ} (hc : c ≤ a + π) (hU : Unit1 K c)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) {P : Plane} (hP : Supp K c P) (ht : t₁ ∈ Ioo a c)
    (hP1 : Supp K t₁ P) : Single K c P ∨ (c < a + π ∧ Supp K a P) := by
  have := H.refl.single_or (a := -c) (c := -a) (t₁ := -t₁) (P := ReducedBody.refl P)
    (by linarith) (by rwa [unit1_refl, neg_neg])
    (by intro t ht; rw [unit1_refl]; exact hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by rwa [supp_refl, neg_neg]) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (by rwa [supp_refl, neg_neg])
  rw [single_refl, supp_refl, neg_neg, neg_neg] at this
  exact this.imp id fun h => ⟨by linarith [h.1], h.2⟩

theorem quant' {c f : ℝ} (hcf : f < c) (hf : c - π / 2 ≤ f) (hU : Unit1 K c)
    (hM : ∀ t ∈ Ioo f c, ¬ Unit1 K t) {P A : Plane} (hPa : Supp K c P) (hPf : Supp K f P)
    (hS : Single K f P) (hA : Supp K c A) (hAP : A ≠ P) :
    ∃ η > 0, ∃ e₀ > 0, ∀ e, 0 < e → e < e₀ → ∀ t, |t - c| < η →
      1 ≤ h (cut K f e) t + h (cut K f e) (t + π) := by
  obtain ⟨η, hη, e₀, he₀, h1⟩ := H.refl.quant (a := -c) (f := -f) (P := ReducedBody.refl P)
    (A := ReducedBody.refl A) (by linarith) (by linarith) (by rwa [unit1_refl, neg_neg])
    (by intro t ht; rw [unit1_refl]; exact hM _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by rwa [supp_refl, neg_neg]) (by rwa [supp_refl, neg_neg]) (by rwa [single_refl, neg_neg])
    (by rwa [supp_refl, neg_neg])
    (fun h => hAP (by rw [← refl_refl A, h, refl_refl]))
  refine ⟨η, hη, e₀, he₀, fun e he he' t ht => ?_⟩
  have := h1 e he he' (-t) (by rw [← abs_neg]; convert ht using 2; ring)
  rwa [cut_refl, neg_neg, h_refl, h_refl, h_neg_add_pi, neg_neg] at this

/-- An extreme point supporting a whole interval between two directions of width one is the only
support point at one of the ends. -/
theorem edge {a c : ℝ} (hac : a < c) (hc : c < a + π) (hUa : Unit1 K a) (hUc : Unit1 K c)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) {P : Plane} (hPa : Supp K a P) (hPc : Supp K c P) :
    Single K a P ∨ Single K c P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ∃ A, Supp K a A ∧ A ≠ P := by unfold Single at h1; push Not at h1; exact h1
  have h2' : ∃ A, Supp K c A ∧ A ≠ P := by unfold Single at h2; push Not at h2; exact h2
  obtain ⟨A, hA, hAP⟩ := h1'
  obtain ⟨B, hB, hBP⟩ := h2'
  set f := (a + c) / 2 with hf
  have hSf : Single K f P := fun y hy =>
    hPa.unique H.comp hPc (by linarith) (by linarith) (by linarith) hy
  have hPf : Supp K f P := hPa.between H.comp hPc (by linarith) (by linarith) (by linarith)
  obtain ⟨t₀, h3, h4, ⟨x, h5, h6⟩, h7⟩ := H.cut_seq f
  obtain rfl := hSf x h6
  rw [abs_lt] at h3
  rcases lt_trichotomy t₀ a with h | rfl | h
  · exact hAP (h5.unique H.comp h6 h (by linarith) (by linarith) hA)
  · obtain ⟨η, hη, e₀, he₀, h8⟩ := H.quant (f := f) (by linarith) (by linarith) hUa
      (fun t ht => hM t ⟨ht.1, by linarith [ht.2]⟩) hPa hPf hSf hA hAP
    obtain ⟨e, he, he', t, ht, h9⟩ := h7 η hη e₀ he₀
    linarith [h8 e he he' t ht]
  · rcases lt_trichotomy t₀ c with h' | rfl | h'
    · exact hM t₀ ⟨h, h'⟩ h4
    · obtain ⟨η, hη, e₀, he₀, h8⟩ := H.quant' (f := f) (by linarith) (by linarith) hUc
        (fun t ht => hM t ⟨by linarith [ht.1], ht.2⟩) hPc hPf hSf hB hBP
      obtain ⟨e, he, he', t, ht, h9⟩ := h7 η hη e₀ he₀
      linarith [h8 e he he' t ht]
    · exact hBP (h6.unique H.comp h5 (by linarith) h' (by linarith) hB)

/-- One support point serves for the whole closed gap. -/
theorem common {a c : ℝ} (hac : a < c) (hc : c ≤ a + π) (hUa : Unit1 K a) (hUc : Unit1 K c)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) : c < a + π ∧ ∃ P, Supp K a P ∧ Supp K c P := by
  have hM' : ∀ t ∈ Ioo (a + π) (c + π), ¬ Unit1 K t := fun t ht h =>
    hM (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩ h.sub_pi
  obtain ⟨P, t, ht, hP1, hP2⟩ := H.start hac hM
  rcases H.single_or hc hUa hM hP1 ht hP2 with h1 | ⟨h1, h2⟩
  swap; · exact ⟨h1, P, hP1, h2⟩
  obtain ⟨P', t', ht', hP1', hP2'⟩ := H.start' hac hM
  rcases H.single_or' hc hUc hM hP1' ht' hP2' with h1' | ⟨h1', h2'⟩
  swap; · exact ⟨h1', P', h2', hP1'⟩
  exfalso
  obtain ⟨Q, s, hs, hQ1, hQ2⟩ := H.start (a := a + π) (c := c + π) (by linarith) hM'
  rcases H.single_or (by linarith) hUa.pi hM' hQ1 hs hQ2 with h3 | ⟨h3, h4⟩
  · exact H.not_single_single hac hc hUa hM h1 h3
  · rcases H.edge (by linarith) h3 hUa.pi hUc.pi hM' hQ1 h4 with h5 | h5
    · exact H.not_single_single hac hc hUa hM h1 h5
    · exact H.not_single_single' hac hc hUc hM h1' h5

/-- **Structure of a gap.** `P` and `Q` are opposite support points on the whole gap, and at each
end exactly one of the two sides is a single point; the side alternates. -/
theorem gap {a c : ℝ} (hac : a < c) (hc : c ≤ a + π) (hUa : Unit1 K a) (hUc : Unit1 K c)
    (hM : ∀ t ∈ Ioo a c, ¬ Unit1 K t) :
    c < a + π ∧ ∃ P Q, Supp K a P ∧ Supp K c P ∧ Supp K (a + π) Q ∧ Supp K (c + π) Q ∧
      ((Single K c P ∧ Single K (a + π) Q) ∨ (Single K a P ∧ Single K (c + π) Q)) := by
  have hM' : ∀ t ∈ Ioo (a + π) (c + π), ¬ Unit1 K t := fun t ht h =>
    hM (t - π) ⟨by linarith [ht.1], by linarith [ht.2]⟩ h.sub_pi
  obtain ⟨h1, P, hPa, hPc⟩ := H.common hac hc hUa hUc hM
  obtain ⟨h2, Q, hQa, hQc⟩ := H.common (by linarith) (by linarith) hUa.pi hUc.pi hM'
  refine ⟨h1, P, Q, hPa, hPc, hQa, hQc, ?_⟩
  rcases H.edge hac h1 hUa hUc hM hPa hPc with h3 | h3 <;>
    rcases H.edge (by linarith) h2 hUa.pi hUc.pi hM' hQa hQc with h4 | h4
  · exact (H.not_single_single hac hc hUa hM h3 h4).elim
  · exact Or.inr ⟨h3, h4⟩
  · exact Or.inl ⟨h3, h4⟩
  · exact (H.not_single_single' hac hc hUc hM h3 h4).elim

end Red
end ReducedBody
