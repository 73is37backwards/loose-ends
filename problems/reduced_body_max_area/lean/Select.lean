module

public import problems.reduced_body_max_area.lean.Near

@[expose] public section

/-! The largest gap, the case of small gaps, and the choice between the certificates. -/

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ReducedBody
open Pack

theorem unit1_per (K : Set Plane) : Function.Periodic (Unit1 K) π := fun t =>
  propext ⟨fun h => by simpa using h.sub_pi, fun h => h.pi⟩

/-- There is an interval without directions of width one which is at least as long as every gap. -/
theorem Red.max_gap {K : Set Plane} (H : Red K) (hU : ∃ a, Unit1 K a) :
    ∃ s t, s ≤ t ∧ t ≤ s + π ∧ Unit1 K s ∧ Unit1 K t ∧ (∀ r ∈ Ioo s t, ¬ Unit1 K r) ∧
      ∀ s' t' σ, IsGap K s' t' σ → t' - s' ≤ t - s := by
  obtain ⟨a, ha⟩ := hU
  have hcl := isClosed_unit1 H.comp H.ne
  set C : Set (ℝ × ℝ) := (Icc a (a + π) ×ˢ Icc a (a + 2 * π)) ∩
    ({p | p.1 ≤ p.2} ∩ ({p | p.2 ≤ p.1 + π} ∩ ({p | Unit1 K p.1} ∩ ({p | Unit1 K p.2} ∩
      ⋂ r ∈ {r | Unit1 K r}, ({p : ℝ × ℝ | r ≤ p.1} ∪ {p | p.2 ≤ r}))))) with hC
  have hc : IsCompact C := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    refine (isClosed_le continuous_fst continuous_snd).inter
      ((isClosed_le continuous_snd (by fun_prop)).inter ((hcl.preimage continuous_fst).inter
        ((hcl.preimage continuous_snd).inter (isClosed_biInter fun r _ => ?_))))
    exact (isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_snd continuous_const)
  have hp := pi_pos
  have hne : C.Nonempty := by
    refine ⟨(a, a), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩, ?_, ?_, ha, ha, ?_⟩
    · show a ≤ a; exact le_rfl
    · show a ≤ a + π; linarith
    · simp only [mem_iInter]; intro r _
      exact (le_total r a).imp id id
  obtain ⟨⟨s, t⟩, ⟨-, h1, h2, h3, h4, h5⟩, hm⟩ := hc.exists_isMaxOn hne
    (f := fun p : ℝ × ℝ => p.2 - p.1) (by fun_prop)
  simp only [mem_iInter] at h5
  refine ⟨s, t, h1, h2, h3, h4, fun r hr hU => ?_, fun s' t' σ G => ?_⟩
  · rcases h5 r hU with h | h
    · exact absurd hr.1 (not_lt.2 h)
    · exact absurd hr.2 (not_lt.2 h)
  · obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hp s' a
    have per : ∀ x, Unit1 K (x + n • π) ↔ Unit1 K x := fun x =>
      iff_of_eq ((unit1_per K).zsmul n x)
    have e := hm (a := (s' + n • π, t' + n • π)) ⟨⟨⟨hn.1, hn.2.le⟩, ⟨by linarith [hn.1, G.1], by
      linarith [hn.2, G.2.1]⟩⟩, by show s' + n • π ≤ t' + n • π; linarith [G.1], by
      show t' + n • π ≤ s' + n • π + π; linarith [G.2.1], (per s').2 G.left, (per t').2 G.right, by
      simp only [mem_iInter]
      intro r hr
      rcases le_or_gt r (s' + n • π) with h | h
      · exact Or.inl h
      · refine Or.inr (le_of_not_gt fun (h' : r < t' + n • π) => G.2.2.1.2.2 (r - n • π) ⟨by linarith, by linarith⟩ ?_)
        rw [← per]; simpa using hr⟩
    simp only [mem_ofPred_eq] at e
    linarith

/-! Small gaps -/

theorem tan_small_le {r : ℝ} (h0 : 0 < r) (h1 : r < π) (h : tan (r / 2) ≤ 32 / 102) :
    2 * tan (r / 2) ≤ 1.03393 * r := by
  have h2 : 0 ≤ tan (r / 2) := (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).le
  have h3 := atan_cubic h2
  rw [arctan_tan (by linarith) (by linarith)] at h3
  generalize tan (r / 2) = t at *
  have h4 : t ^ 2 ≤ (32 / 102) ^ 2 := by gcongr
  nlinarith

theorem cost_small {K : Set Plane} {o : Plane} {a x x' : ℝ} (h0 : 0 < x) (h1 : x < x') (h2 : x' < π) :
    cost K o (a + x) (a + x') ≤ 2 * tan ((x' - x) / 2) + cos x / sin x * dd K o (a + x) ^ 2 -
      cos x' / sin x' * dd K o (a + x') ^ 2 := by
  have p1 := yy_pos h0 (h1.trans h2); have p2 := yy_pos (h0.trans h1) h2
  have p3 := yy_lt h0 h1 h2
  rw [Frame.cost_eq 0 h0 h1 h2, tan_yy h0 h1 h2, cst]
  generalize inn _ _ x x' / (2 * yy x * yy x') = z
  have : 0 ≤ 2 * (yy x - yy x') * (1 + yy x * yy x') * (yy x * yy x' * z ^ 2) := by
    have : 0 ≤ yy x - yy x' := by linarith
    positivity
  have e : 2 * (yy x - yy x') / (1 + yy x * yy x') = 2 * ((yy x - yy x') / (1 + yy x * yy x')) := by ring
  rw [e]
  linarith

theorem Red.small {K : Set Plane} (H : Red K) (hint : (interior K).Nonempty) {a g : ℝ}
    (hU : Unit1 K a) (hgπ : g < π) (hg : ∀ s t σ, IsGap K s t σ → t - s ≤ g)
    (hT : tan (g / 2) ≤ 32 / 102) : volume K ≤ ENNReal.ofReal (1 / 4 * (3249 / 1000)) := by
  have hp := pi_pos
  obtain ⟨p, q, e, hP, hQ⟩ := H.chord hU
  set o : Plane := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q with ho
  have hoK : o ∈ K := H.conv hP.1 hQ.1 (by norm_num) (by norm_num) (by norm_num)
  have e1 : ⟪p, u a⟫ - ⟪q, u a⟫ = 1 := by rw [← inner_sub_left, e, inner_u_self]
  have d0 : dd K o a = 0 := by
    rw [dd, supp, ← hP.2, ho, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
  have d1 : dd K o (a + π) = 0 := by
    rw [dd] at d0 ⊢; rw [supp_opp hU]; linarith
  obtain ⟨δ, hδ, h1⟩ := tan_small (δ := 32 / 102) (by norm_num)
  have hr : ∀ s t, Step K δ s t → 2 * tan ((t - s) / 2) ≤ 1.03393 * (t - s) := by
    rintro s t ⟨s1, s2, s3, s4, s5 | ⟨σ, G⟩⟩
    · exact tan_small_le (by linarith) (by linarith) (h1 _ (by linarith) (by linarith) (by linarith))
    · exact tan_small_le (by linarith) (by linarith)
        ((tan_mono' (by linarith) (hg _ _ _ G) hgπ).trans hT)
  have key : ∀ t c, Path K o δ a t c → ∀ x, t = a + x → x < π → (x = 0 ∧ c = 0) ∨
      (0 < x ∧ c ≤ 1.03393 * x - cos x / sin x * dd K o (a + x) ^ 2) := by
    intro t c P
    induction P with
    | refl => intro x hx _; exact Or.inl ⟨by linarith, rfl⟩
    | @step t r c P S ih =>
      intro x' hx' hx1
      subst hx'
      obtain ⟨x, rfl⟩ : ∃ x, t = a + x := ⟨t - a, by ring⟩
      have h2 := hr _ _ S
      have h3 : x < x' := by linarith [S.1]
      rw [show a + x' - (a + x) = x' - x by ring] at h2
      rcases ih x rfl (h3.trans hx1) with ⟨rfl, rfl⟩ | ⟨h4, h5⟩
      · refine Or.inr ⟨h3, ?_⟩
        rw [zero_add, cost, add_zero, d0, loss, show a + x' - a = x' by ring]
        rw [sub_zero] at h2
        have : ((0 ^ 2 + dd K o (a + x') ^ 2) * cos x' - 2 * 0 * dd K o (a + x')) / sin x' =
          cos x' / sin x' * dd K o (a + x') ^ 2 := by ring
        rw [this]; linarith
      · refine Or.inr ⟨h4.trans h3, ?_⟩
        have := cost_small (K := K) (o := o) (a := a) h4 h3 hx1
        linarith
  obtain ⟨c, hc⟩ : ∃ c, Path K o δ a (a + π) c := by
    obtain ⟨b, hb, hUb⟩ : ∃ b ∈ Ioo a (a + π), Unit1 K b := by
      by_contra hn
      push Not at hn
      rcases H.isGap (by linarith) le_rfl hU hU.pi hn with G | G <;> exact absurd G.2.1 (lt_irrefl _)
    obtain ⟨c, hc⟩ := H.exists_path' o hδ hU hUb hb.1.le hb.2
    obtain ⟨c', hc'⟩ := H.exists_path' o hδ hUb hU.pi hb.2.le (by linarith [hb.1])
    exact ⟨_, hc.trans hc'⟩
  refine (hc.area H.comp H.conv hint hoK).trans (ENNReal.ofReal_le_ofReal ?_)
  have hf : c ≤ 1.03393 * π := by
    generalize ht' : a + π = t' at hc
    cases hc with
    | refl => linarith
    | @step t _ c hc S =>
      subst ht'
      obtain ⟨x, rfl⟩ : ∃ x, t = a + x := ⟨t - a, by ring⟩
      have h2 := hr _ _ S
      have h3 : x < π := by linarith [S.1]
      rw [show a + π - (a + x) = π - x by ring] at h2
      rcases key _ _ hc x rfl h3 with ⟨rfl, rfl⟩ | ⟨h4, h5⟩
      · have := S.2.2.2.1; linarith
      · rw [cost, d1, loss, show a + π - (a + x) = π - x by ring, cos_pi_sub, sin_pi_sub]
        have : ((dd K o (a + x) ^ 2 + 0 ^ 2) * -cos x - 2 * dd K o (a + x) * 0) / sin x =
          -(cos x / sin x * dd K o (a + x) ^ 2) := by ring
        rw [this]; linarith
  have := pi_lt_d4
  linarith

/-! The choice of the certificate -/

/-- A second gap which is almost as long as the first one and close to it. -/
def Near2 (K : Set Plane) (a g n : ℝ) : Prop :=
  ∃ x x' σ, g ≤ x ∧ x' ≤ π ∧ IsGap K (a + x) (a + x') σ ∧
    1 + yy x * yy x' ≤ 2 * (yy x - yy x') ∧
    ((σ = 1 ∧ 23 / 16 ≤ yy x) ∨ (σ = -1 ∧ yy x' ≤ n / 32))

theorem nearX_of {K : Set Plane} {a g : ℝ} {n : Int} (h : ¬ Near2 K a g n) :
    ∀ x x' (σ : Int), g ≤ x → x' ≤ π → IsGap K (a + x) (a + x') σ →
      ∀ G ∈ nearX n σ, ∃ q ∈ G, ∀ ζ, q.ev (yy x) (yy x') ζ < 0 := by
  intro x x' σ h1 h2 G A hA
  have hσ : σ = 1 ∨ σ = -1 := by rcases G.sq with h | h <;> [left; right] <;> exact_mod_cast h
  by_cases hd : 1 + yy x * yy x' ≤ 2 * (yy x - yy x')
  · rcases hσ with rfl | rfl
    · have h3 : yy x < 23 / 16 := by
        by_contra hn
        exact h ⟨x, x', _, h1, h2, G, hd, Or.inl ⟨by norm_num, not_lt.1 hn⟩⟩
      simp only [nearX, ite_true, List.mem_singleton] at hA
      subst hA
      refine ⟨_, List.mem_cons_self .., fun ζ => ?_⟩
      simp only [E.ev]; push_cast; linarith
    · have h3 : (n : ℝ) / 32 < yy x' := by
        by_contra hn
        exact h ⟨x, x', _, h1, h2, G, hd, Or.inr ⟨by norm_num, not_lt.1 hn⟩⟩
      simp only [nearX, show ¬ ((-1 : Int) = 1) by decide, ite_false, List.mem_singleton] at hA
      subst hA
      refine ⟨_, List.mem_cons_self .., fun ζ => ?_⟩
      simp only [E.ev]; push_cast; linarith
  · refine ⟨.add (.mul (.c 2) eE) (.mul (.c (-1)) sE), ?_, fun ζ => ?_⟩
    · rcases hσ with rfl | rfl <;> simp [nearX] at hA <;> simp [hA]
    · simp only [E.ev, eE, sE]; push_cast; linarith

theorem limit_val : 1 / 4 * (3249 / 1000 + 1 / 100000) < (π + √3) / 6 := by
  have h1 := pi_gt_d6
  have h2 : (1.73205 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem lt_of_near {A : ℝ≥0∞} {s : ℝ} (hs : 0 < s)
    (h : ∀ ε > 0, A ≤ ENNReal.ofReal (1 / 4 * (2 * π / 3 + 2 * √3 / 3 - s + ε))) :
    A < ENNReal.ofReal ((π + √3) / 6) := by
  refine (h (s / 2) (by positivity)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 (by linarith))
  positivity

theorem volume_refl (K : Set Plane) : volume (refl '' K) = volume K := by
  rw [Measure.addHaar_image_linearMap]
  have : LinearMap.det refl = -1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, refl]
  rw [this]; simp

theorem interior_refl {K : Set Plane} (h : (interior K).Nonempty) :
    (interior (refl '' K)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  have e : refl '' K = refl ⁻¹' K := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [refl_refl] using hx
    · intro hy; exact ⟨refl y, hy, refl_refl y⟩
  refine ⟨refl x, ?_⟩
  rw [e]
  refine preimage_interior_subset_interior_preimage continuous_refl ?_
  simpa [refl_refl] using hx

theorem yy_sub {g r : ℝ} (hg : 0 < g) (hr : 0 ≤ r) (h : g + r < π) :
    yy (g + r) * (1 + yy g * tan (r / 2)) = yy g - tan (r / 2) := by
  have c1 : 0 < sin (g / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c2 : 0 < sin ((g + r) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c3 : 0 < cos (r / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : (g + r) / 2 = g / 2 + r / 2 := by ring
  rw [e, sin_add] at c2
  rw [tan_eq_sin_div_cos, yy, yy, e, cos_add, sin_add, div_mul_eq_mul_div, div_eq_iff c2.ne']
  field_simp

/-- The near case, for both signs of the second gap. -/
theorem NearCert.near2 {v v' : VP} (C : NearCert v v') {K : Set Plane} (H : Red K)
    (hint : (interior K).Nonempty) {a g n : ℝ} (hg0 : 0 < g) (hgπ : g < π)
    (hUa : Unit1 K a) (hUg : Unit1 K (a + g)) (G : IsGap K a (a + g) 1)
    (hg : ∀ s t σ, IsGap K s t σ → t - s ≤ g) (h1 : 52 / 32 ≤ yy g) (h2 : yy g ≤ 58 / 32)
    (hn : 23 / 16 * (1 + yy g * (n / 32)) ≤ yy g - n / 32) (hN : Near2 K a g n) :
    volume K < ENNReal.ofReal ((π + √3) / 6) := by
  obtain ⟨x, x', σ, a1, a2, G', hd, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := hN
  · obtain ⟨o, mm, F⟩ := H.frame hg0 hgπ hUa hUg G
    have hα : g < x := by
      rcases a1.eq_or_lt with rfl | h
      · exact (H.gap_adj hUg G G').elim
      · exact h
    obtain ⟨s, hs, h4⟩ := C.bound F hint h1 h2 (fun x x' σ _ _ G => by linarith [hg _ _ _ G]) hα a2 G'
      G'.left G'.right h3 (by linarith)
    exact lt_of_near hs h4
  · -- the reflected body, with the reflection of the first gap as first gap
    have H' := H.refl
    have hx' : x < x' := by linarith [G'.1]
    have b1 : IsGap (refl '' K) (-(a + g) + π) (-(a + g) + π + g) 1 := by
      have := G.refl.pi
      rw [neg_neg] at this
      rwa [show -(a + g) + π + g = -a + π by ring]
    have b2 : IsGap (refl '' K) (-(a + g) + π + (g + (π - x'))) (-(a + g) + π + (g + (π - x))) 1 := by
      have := G'.refl.pi.pi
      rw [neg_neg, neg_neg] at this
      rwa [show -(a + g) + π + (g + (π - x')) = -(a + x') + π + π by ring,
        show -(a + g) + π + (g + (π - x)) = -(a + x) + π + π by ring]
    obtain ⟨o, mm, F⟩ := H'.frame hg0 hgπ b1.left b1.right b1
    have hα : g < g + (π - x') := by
      rcases a2.eq_or_lt with rfl | h
      · rw [sub_self, add_zero] at b2
        exact (H'.gap_adj b1.right b1 b2).elim
      · linarith
    have hx0 : 0 < x := hg0.trans_le a1
    have e1 : tan ((π - x') / 2) = yy x' := by
      rw [show (π - x') / 2 = π / 2 - x' / 2 by ring, tan_pi_div_two_sub, yy, tan_eq_sin_div_cos,
        inv_div]
    have hy' := yy_nonneg (hx0.trans hx') a2
    have e2 := yy_sub (g := g) (r := π - x') hg0 (by linarith) (by linarith)
    rw [e1] at e2
    have hyg := yy_pos hg0 hgπ
    have h5 : 23 / 16 ≤ yy (g + (π - x')) := by
      by_contra hc
      have : yy (g + (π - x')) * (1 + yy g * yy x') < 23 / 16 * (1 + yy g * yy x') :=
        mul_lt_mul_of_pos_right (not_le.1 hc) (by positivity)
      nlinarith
    have h6 : 1 / 2 * (1 + yy (g + (π - x')) * yy (g + (π - x))) ≤
        yy (g + (π - x')) - yy (g + (π - x)) := by
      have t1 := tan_yy' (x := g + (π - x')) (x' := g + (π - x)) (by linarith) (by linarith)
        (by linarith)
      have t2 := tan_yy' hx0 hx' a2
      rw [show g + (π - x) - (g + (π - x')) = x' - x by ring, ← t2] at t1
      have p1 := yy_nonneg (x := g + (π - x')) (by linarith) (by linarith)
      have p2 := yy_nonneg (x := g + (π - x)) (by linarith) (by linarith)
      have p3 := yy_nonneg hx0 (by linarith)
      have q1 : 0 < 1 + yy (g + (π - x')) * yy (g + (π - x)) := by positivity
      have q2 : 0 < 1 + yy x * yy x' := by positivity
      rw [← le_div_iff₀ q1, t1, le_div_iff₀ q2]; linarith
    obtain ⟨s, hs, h4⟩ := C.bound F (interior_refl hint) h1 h2 (fun x x' σ _ _ G => by
        have := G.refl
        rw [refl_image_image] at this
        linarith [hg _ _ _ this]) hα (by linarith) b2 b2.left b2.right h5 h6
    rw [← volume_refl]
    exact lt_of_near hs h4

end ReducedBody
