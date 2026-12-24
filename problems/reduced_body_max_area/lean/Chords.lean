module

public import problems.reduced_body_max_area.lean.Structure
public import problems.reduced_body_max_area.lean.AreaSum

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace ReducedBody

/-- `m` is twice the midpoint, seen from `o`, of a unit chord of `K` in the direction `u t`. -/
def Mid (K : Set Plane) (o : Plane) (t : ℝ) (m : Plane) : Prop :=
  ∃ p q, p - q = u t ∧ Supp K t p ∧ Supp K (t + π) q ∧ m = p + q - (2 : ℝ) • o

theorem inner_u_self (t : ℝ) : ⟪u t, u t⟫ = 1 := by rw [u_inner]; simp

theorem supp_le {K : Set Plane} (hK : IsCompact K) {t : ℝ} {p x : Plane} (hp : Supp K t p)
    (hx : x ∈ K) : ⟪x, u t⟫ ≤ ⟪p, u t⟫ := by rw [hp.2]; exact le_h hK hx t

theorem supp_pi_le {K : Set Plane} (hK : IsCompact K) {t : ℝ} {q x : Plane}
    (hq : Supp K (t + π) q) (hx : x ∈ K) : ⟪q, u t⟫ ≤ ⟪x, u t⟫ := by
  have := supp_le hK hq hx; rw [u_pi, inner_neg_right, inner_neg_right] at this; linarith

theorem Red.exists_mid {K : Set Plane} (H : Red K) {t : ℝ} (ht : Unit1 K t) (o : Plane) :
    ∃ m, Mid K o t m := by
  obtain ⟨p, q, h1, h2, h3⟩ := H.chord ht; exact ⟨_, p, q, h1, h2, h3, rfl⟩

namespace Mid
variable {K : Set Plane} {o m m' : Plane} {s t : ℝ}

theorem dd_eq (h : Mid K o t m) : dd K o t = ⟪m, u t⟫ := by
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := h
  have h4 : ⟪p - q, u t⟫ = 1 := by rw [h1, inner_u_self]
  rw [inner_sub_left] at h4
  rw [dd, supp, ← h2.2, inner_sub_left, inner_add_left, real_inner_smul_left]; linarith

/-- The basic constraint between two chords. -/
theorem abs_le (hK : IsCompact K) (h : Mid K o s m) (h' : Mid K o t m') :
    |⟪m - m', u t⟫| ≤ 1 - cos (s - t) := by
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := h
  obtain ⟨p', q', h1', h2', h3', rfl⟩ := h'
  have e1 : ⟪p - q, u t⟫ = cos (s - t) := by rw [h1, u_inner]
  have e2 : ⟪p' - q', u t⟫ = 1 := by rw [h1', inner_u_self]
  have l1 := supp_le hK h2' h2.1
  have l2 := supp_pi_le hK h3' h3.1
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at *
  rw [_root_.abs_le]; constructor <;> linarith

/-- The same constraint for the reversed chord. -/
theorem abs_le_rev (hK : IsCompact K) (h : Mid K o s m) (h' : Mid K o t m') :
    |⟪m - m', u t⟫| ≤ 1 + cos (s - t) := by
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := h
  obtain ⟨p', q', h1', h2', h3', rfl⟩ := h'
  have e1 : ⟪p - q, u t⟫ = cos (s - t) := by rw [h1, u_inner]
  have e2 : ⟪p' - q', u t⟫ = 1 := by rw [h1', inner_u_self]
  have l1 := supp_le hK h2' h3.1
  have l2 := supp_pi_le hK h3' h2.1
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at *
  rw [_root_.abs_le]; constructor <;> linarith

end Mid

/-- A gap `(s, t)` of sign `+` (`σ = 1`) or `-` (`σ = -1`). -/
def IsGap (K : Set Plane) (s t σ : ℝ) : Prop :=
  s < t ∧ t < s + π ∧ (Unit1 K s ∧ Unit1 K t ∧ ∀ r ∈ Ioo s t, ¬ Unit1 K r) ∧
    ∃ P Q, Supp K s P ∧ Supp K t P ∧ Supp K (s + π) Q ∧ Supp K (t + π) Q ∧
      ((σ = 1 ∧ Single K t P ∧ Single K (s + π) Q) ∨ (σ = -1 ∧ Single K s P ∧ Single K (t + π) Q))

theorem Red.isGap {K : Set Plane} (H : Red K) {s t : ℝ} (hst : s < t) (ht : t ≤ s + π)
    (hs : Unit1 K s) (ht' : Unit1 K t) (hM : ∀ r ∈ Ioo s t, ¬ Unit1 K r) :
    IsGap K s t 1 ∨ IsGap K s t (-1) := by
  obtain ⟨h1, P, Q, h2, h3, h4, h5, h6 | h6⟩ := H.gap hst ht hs ht' hM
  · exact Or.inl ⟨hst, h1, ⟨hs, ht', hM⟩, P, Q, h2, h3, h4, h5, Or.inl ⟨rfl, h6⟩⟩
  · exact Or.inr ⟨hst, h1, ⟨hs, ht', hM⟩, P, Q, h2, h3, h4, h5, Or.inr ⟨rfl, h6⟩⟩

theorem IsGap.sq {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) : σ = 1 ∨ σ = -1 := by
  obtain ⟨-, -, -, P, Q, -, -, -, -, h | h⟩ := G <;> simp [h.1]

theorem IsGap.left {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) : Unit1 K s := G.2.2.1.1
theorem IsGap.right {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) : Unit1 K t := G.2.2.1.2.1

theorem supp_diff {K : Set Plane} {t : ℝ} {P Q : Plane} (hU : Unit1 K t) (h1 : Supp K t P)
    (h2 : Supp K (t + π) Q) : ⟪P, u t⟫ - ⟪Q, u t⟫ = 1 := by
  have h3 := h1.2; have h4 := h2.2
  rw [u_pi, inner_neg_right] at h4; unfold Unit1 at hU; linarith

/-- In a gap the constraint between the chords is an equality. -/
theorem IsGap.mid {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) (hs : Unit1 K s)
    (ht : Unit1 K t) {o m m' : Plane} (h : Mid K o s m) (h' : Mid K o t m') :
    ⟪m - m', u t⟫ = -σ * (1 - cos (t - s)) ∧ ⟪m' - m, u s⟫ = σ * (1 - cos (t - s)) := by
  obtain ⟨-, -, -, P, Q, a1, a2, a3, a4, a5⟩ := G
  have e1 := supp_diff hs a1 a3
  have e2 := supp_diff ht a2 a4
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := h
  obtain ⟨p', q', h1', h2', h3', rfl⟩ := h'
  have c1 : ⟪p - q, u t⟫ = cos (t - s) := by rw [h1, u_inner, ← cos_neg, neg_sub]
  have c2 : ⟪p - q, u s⟫ = 1 := by rw [h1, inner_u_self]
  have c3 : ⟪p' - q', u s⟫ = cos (t - s) := by rw [h1', u_inner]
  have c4 : ⟪p' - q', u t⟫ = 1 := by rw [h1', inner_u_self]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at *
  rcases a5 with ⟨rfl, b1, b2⟩ | ⟨rfl, b1, b2⟩
  · obtain rfl := b1 _ h2'; obtain rfl := b2 _ h3
    constructor <;> linarith
  · obtain rfl := b1 _ h2; obtain rfl := b2 _ h3'
    constructor <;> linarith

/-- Two consecutive gaps have opposite signs. -/
theorem Red.gap_adj {K : Set Plane} (H : Red K) {r s t : ℝ} (hs : Unit1 K s) {σ : ℝ}
    (h1 : IsGap K r s σ) (h2 : IsGap K s t σ) : False := by
  obtain ⟨g1, g1', gM, P, Q, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨g2, g2', gM', P', Q', b1, b2, b3, b4, b5⟩ := h2
  rcases a5 with ⟨rfl, c1, c2⟩ | ⟨rfl, c1, c2⟩ <;> rcases b5 with ⟨e, d1, d2⟩ | ⟨e, d1, d2⟩
  · exact H.not_single_single g2 g2'.le hs gM'.2.2 c1 d2
  · norm_num at e
  · norm_num at e
  · exact H.not_single_single g2 g2'.le hs gM'.2.2 d1 c2

/-- Changing the base direction by `π` changes the sign of a gap. -/
theorem IsGap.pi {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) : IsGap K (s + π) (t + π) (-σ) := by
  obtain ⟨g1, g1', gM, P, Q, a1, a2, a3, a4, a5⟩ := G
  refine ⟨by linarith, by linarith, ⟨gM.1.pi, gM.2.1.pi, ?_⟩, Q, P, a3, a4, ?_, ?_, ?_⟩
  · intro r hr h
    exact gM.2.2 (r - π) ⟨by linarith [hr.1], by linarith [hr.2]⟩ h.sub_pi
  · have := a1.two_pi; rwa [show s + 2 * π = s + π + π by ring] at this
  · have := a2.two_pi; rwa [show t + 2 * π = t + π + π by ring] at this
  · have key : ∀ {r R}, Single K r R → Single K (r + π + π) R := by
      intro r R h y hy
      exact h y (Supp.of_two_pi (by rwa [show r + 2 * π = r + π + π by ring]))
    rcases a5 with ⟨rfl, c1, c2⟩ | ⟨rfl, c1, c2⟩
    · exact Or.inr ⟨rfl, c2, key c1⟩
    · exact Or.inl ⟨by norm_num, c2, key c1⟩

/-- Reflection changes the sign of a gap. -/
theorem IsGap.refl {K : Set Plane} {s t σ : ℝ} (G : IsGap K s t σ) :
    IsGap (refl '' K) (-t) (-s) (-σ) := by
  obtain ⟨g1, g1', gM, P, Q, a1, a2, a3, a4, a5⟩ := G
  have key : ∀ {r R}, Supp K (r + π) R → Supp K (-(-r + π)) R := by
    intro r R h
    exact Supp.of_two_pi (by rwa [show -(-r + π) + 2 * π = r + π by ring])
  have key' : ∀ {r R}, Single K (r + π) R → Single K (-(-r + π)) R := by
    intro r R h y hy
    have := hy.two_pi
    rw [show -(-r + π) + 2 * π = r + π by ring] at this
    exact h y this
  refine ⟨by linarith, by linarith, ⟨?_, ?_, ?_⟩, ReducedBody.refl P, ReducedBody.refl Q,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [unit1_refl, neg_neg]; exact gM.2.1
  · rw [unit1_refl, neg_neg]; exact gM.1
  · intro r hr; rw [unit1_refl]; exact gM.2.2 _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · rw [supp_refl, neg_neg]; exact a2
  · rw [supp_refl, neg_neg]; exact a1
  · rw [supp_refl]; exact key a4
  · rw [supp_refl]; exact key a3
  · simp only [single_refl, neg_neg]
    rcases a5 with ⟨rfl, c1, c2⟩ | ⟨rfl, c1, c2⟩
    · exact Or.inr ⟨rfl, c1, key' c2⟩
    · exact Or.inl ⟨by norm_num, c1, key' c2⟩

section step
variable {K : Set Plane} {o m m' : Plane} {a α β : ℝ}

/-- The constant value inside the interval `(α, β)`. -/
noncomputable def inn (D E α β : ℝ) : ℝ := (D * sin β - E * sin α) / sin (β - α)

theorem u_base (a α β : ℝ) :
    sin (β - α) • u a = sin β • u (a + α) - sin α • u (a + β) := by
  have := u_comb (a + α) (a + β) a
  rw [show a + β - (a + α) = β - α by ring, show a + β - a = β by ring,
    show a - (a + α) = -α by ring, sin_neg, neg_smul, ← sub_eq_add_neg] at this
  exact this

theorem inn_left (m m' : Plane) (hs : sin (β - α) ≠ 0) :
    ⟪m, u a⟫ - inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β =
      -(sin α * ⟪m - m', u (a + β)⟫ / sin (β - α)) := by
  have h1 : sin (β - α) * ⟪m, u a⟫ = sin β * ⟪m, u (a + α)⟫ - sin α * ⟪m, u (a + β)⟫ := by
    rw [← real_inner_smul_right, u_base, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [inn, inner_sub_left]; field_simp; linarith

theorem inn_right (m m' : Plane) (hs : sin (β - α) ≠ 0) :
    ⟪m', u a⟫ - inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β =
      sin β * ⟪m' - m, u (a + α)⟫ / sin (β - α) := by
  have h1 : sin (β - α) * ⟪m', u a⟫ = sin β * ⟪m', u (a + α)⟫ - sin α * ⟪m', u (a + β)⟫ := by
    rw [← real_inner_smul_right, u_base, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [inn, inner_sub_left]; field_simp; linarith

/-- A step between two directions of width one: `ξ` moves by at most `T sin` on each side. -/
theorem step_exists (hK : IsCompact K) (h0 : 0 < α) (h1 : α < β) (h2 : β < π)
    (h : Mid K o (a + α) m) (h' : Mid K o (a + β) m') :
    ∃ τ₁ τ₂ : ℝ, |τ₁| ≤ 1 ∧ |τ₂| ≤ 1 ∧
      inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β = ⟪m, u a⟫ - τ₁ * (tan ((β - α) / 2) * sin α) ∧
      ⟪m', u a⟫ = inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β + τ₂ * (tan ((β - α) / 2) * sin β) := by
  have hs : 0 < sin (β - α) := sin_pos' (by linarith) (by linarith)
  have hc : 0 < 1 - cos (β - α) := by
    have : cos (β - α) < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
    rw [cos_zero] at this; linarith
  have e1 := h.abs_le hK h'
  have e2 := h'.abs_le hK h
  rw [show a + α - (a + β) = -(β - α) by ring, cos_neg] at e1
  rw [show a + β - (a + α) = β - α by ring] at e2
  refine ⟨-⟪m - m', u (a + β)⟫ / (1 - cos (β - α)), ⟪m' - m, u (a + α)⟫ / (1 - cos (β - α)), ?_, ?_, ?_, ?_⟩
  · rwa [abs_div, abs_neg, abs_of_pos hc, div_le_one hc]
  · rwa [abs_div, abs_of_pos hc, div_le_one hc]
  · have := inn_left (a := a) m m' hs.ne'
    rw [tan_half_eq (by linarith) (by linarith)]
    have hc' := hc.ne'; have hs' := hs.ne'
    have e : -⟪m - m', u (a + β)⟫ / (1 - cos (β - α)) * ((1 - cos (β - α)) / sin (β - α) * sin α) =
        -(sin α * ⟪m - m', u (a + β)⟫ / sin (β - α)) := by field_simp
    rw [e]; linarith
  · have := inn_right (a := a) m m' hs.ne'
    rw [tan_half_eq (by linarith) (by linarith)]
    have hc' := hc.ne'; have hs' := hs.ne'
    have e : ⟪m' - m, u (a + α)⟫ / (1 - cos (β - α)) * ((1 - cos (β - α)) / sin (β - α) * sin β) =
        sin β * ⟪m' - m, u (a + α)⟫ / sin (β - α) := by field_simp
    rw [e]; linarith

theorem step_gap {σ : ℝ} (h0 : 0 < α) (h2 : β < π) (G : IsGap K (a + α) (a + β) σ)
    (hs : Unit1 K (a + α)) (ht : Unit1 K (a + β))
    (h : Mid K o (a + α) m) (h' : Mid K o (a + β) m') :
    inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β = ⟪m, u a⟫ - σ * (tan ((β - α) / 2) * sin α) ∧
    ⟪m', u a⟫ = inn ⟪m, u (a + α)⟫ ⟪m', u (a + β)⟫ α β + σ * (tan ((β - α) / 2) * sin β) := by
  have h1 : α < β := by linarith [G.1]
  have hsp : 0 < sin (β - α) := sin_pos' (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := G.mid hs ht h h'
  rw [show a + β - (a + α) = β - α by ring] at e1 e2
  have i1 := inn_left (a := a) m m' hsp.ne'
  have i2 := inn_right (a := a) m m' hsp.ne'
  rw [e1] at i1; rw [e2] at i2
  rw [tan_half_eq (by linarith) (by linarith)]
  constructor
  · linear_combination (-1) * i1
  · linear_combination i2

end step
end ReducedBody
