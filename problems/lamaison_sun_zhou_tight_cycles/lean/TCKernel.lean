module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCMass
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCReach

@[expose] public section

namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def reachSet (T : Finset (Tuple k C)) (W : List (Fin k)) (x : Tuple k C) : Finset (Tuple k C) := by
  classical
  exact T.filter (Reach T W x)

omit [Fintype C] [DecidableEq C] in
@[simp] theorem mem_reachSet {T : Finset (Tuple k C)} {W : List (Fin k)} {x y : Tuple k C} :
    y ∈ reachSet T W x ↔ y ∈ T ∧ Reach T W x y := by classical simp [reachSet]

omit [Fintype C] [DecidableEq C] in
theorem reachSet_subset (T : Finset (Tuple k C)) (W : List (Fin k)) (x : Tuple k C) :
    reachSet T W x ⊆ T := fun _ h => (mem_reachSet.mp h).1

noncomputable def badSet (w : C → ℝ) (T : Finset (Tuple k C)) (W : List (Fin k)) : Finset (Tuple k C) := by
  classical
  exact T.filter fun t => mass w (reachSet T W t) ≤ mass w T / 2

omit [Fintype C] [DecidableEq C] in
@[simp] theorem mem_badSet {w : C → ℝ} {T : Finset (Tuple k C)} {W : List (Fin k)} {t : Tuple k C} :
    t ∈ badSet w T W ↔ t ∈ T ∧ mass w (reachSet T W t) ≤ mass w T / 2 := by classical simp [badSet]

def neighbors (T : Finset (Tuple k C)) (i : Fin k) (z : C) (b : Fin k) : Finset C :=
  (T.filter fun x => x i = z).image fun x => x b

omit [Fintype C] in
@[simp] theorem mem_neighbors {T : Finset (Tuple k C)} {i b : Fin k} {z y : C} :
    y ∈ neighbors T i z b ↔ ∃ x ∈ T, x i = z ∧ x b = y := by
  simp [neighbors, and_assoc]

def restrictBox (J : Finset (Fin k)) (A : Fin k → Finset C) : Fin k → Finset C :=
  fun b => if b ∈ J then A b else Finset.univ

omit [DecidableEq C] in
theorem mass_restrictBox {w : C → ℝ} (hw : weightOK w) (J : Finset (Fin k))
    (A : Fin k → Finset C) : mass w (box (restrictBox J A)) = ∏ j ∈ J, colorMass w (A j) := by
  rw [mass_box]
  calc
    (∏ j : Fin k, colorMass w (restrictBox J A j)) = ∏ j ∈ J, colorMass w (restrictBox J A j) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ J)
      intro j _ hj
      simp [restrictBox, hj, colorMass, hw.2]
    _ = _ := Finset.prod_congr rfl fun j hj => by simp [restrictBox, hj]

theorem fiber_restrictBox {w : C → ℝ} (hw : weightOK w) (J : Finset (Fin k))
    (A : Fin k → Finset C) (s : Fin k) (c : C) (hs : s ∉ J) :
    fiberMass w s c (box (restrictBox J A)) = ∏ j ∈ J, colorMass w (A j) := by
  rw [fiberMass_box]
  have hc : c ∈ restrictBox J A s := by simp [restrictBox, hs]
  rw [ite_eq_left hc]
  calc
    (∏ j ∈ Finset.univ.erase s, colorMass w (restrictBox J A j)) =
        ∏ j ∈ J, colorMass w (restrictBox J A j) := by
      symm
      apply Finset.prod_subset
      · intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hs (h ▸ hj), Finset.mem_univ _⟩
      · intro j _ hj
        simp [restrictBox, hj, colorMass, hw.2]
    _ = _ := Finset.prod_congr rfl fun j hj => by simp [restrictBox, hj]

-- AM-GM in an elementary threshold form.
theorem prod_pow_bound_of_mean {ι : Type*} (J : Finset ι) (f : ι → ℝ) (r : ℕ)
    (hr : 0 < r) (hcard : J.card = r) (hf : ∀ i ∈ J, 0 ≤ f i) :
    (∏ i ∈ J, f i) ≤ ((∑ i ∈ J, f i) / (r : ℝ)) ^ r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hsum : 0 < ∑ i ∈ J, (1 : ℝ) := by simpa [hcard] using hr'
  have h := Real.geom_mean_le_arith_mean J (fun _ => (1 : ℝ)) f (by simp) hsum hf
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_one, one_mul, hcard] at h
  have hP : 0 ≤ ∏ i ∈ J, f i := Finset.prod_nonneg hf
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hP _) h hr'.le
  rw [← Real.rpow_mul hP, inv_mul_cancel₀ hr'.ne', Real.rpow_one, Real.rpow_natCast] at hh
  exact hh

theorem complement_product_bound {ι : Type*} (J : Finset ι) (f : ι → ℝ) (r : ℕ)
    (hr : 0 < r) (hcard : J.card = r) (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ 1)
    (hcompl : (2/3 : ℝ)^r < ∏ j ∈ J, (1 - f j)) :
    (∏ j ∈ J, f j) ≤ (1/3 : ℝ)^r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h₁ := prod_pow_bound_of_mean J (fun j => 1 - f j) r hr hcard (fun j hj => sub_nonneg.mpr (hf j hj).2)
  have h₂ := prod_pow_bound_of_mean J f r hr hcard (fun j hj => (hf j hj).1)
  have havg : (2/3 : ℝ) < (∑ j ∈ J, (1 - f j)) / (r : ℝ) := by
    by_contra! h
    have hnn : 0 ≤ (∑ j ∈ J, (1 - f j)) / (r : ℝ) := div_nonneg (Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hf j hj).2)) hr'.le
    exact (not_lt_of_ge ((pow_le_pow_left₀ hnn h r).trans' h₁)) hcompl
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at havg
  have havg2 : (∑ j ∈ J, f j) / (r : ℝ) ≤ (1/3 : ℝ) := by
    rw [sub_div, div_self hr'.ne'] at havg
    linarith
  exact h₂.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun j hj => (hf j hj).1) hr'.le) havg2 r)

-- Find one usable coordinate followed by r usable distinct coordinates avoiding s.
theorem word_select {W : List (Fin k)} {r : ℕ} (hW : W.Nodup) (hlen : r + 2 ≤ W.length)
    (s : Fin k) : ∃ (l R : List (Fin k)) (i : Fin k) (J : Finset (Fin k)),
      W = l ++ i :: R ∧ i ≠ s ∧ i ∉ J ∧ s ∉ J ∧ J.card = r ∧ ∀ j ∈ J, j ∈ R := by
  classical
  rcases W with _ | ⟨a, W⟩
  · simp at hlen
  rcases W with _ | ⟨b, R⟩
  · simp at hlen
  simp only [List.nodup_cons] at hW
  have hR : r ≤ R.length := by simpa using hlen
  by_cases ha : a = s
  · have hb : b ≠ s := by
      intro he; exact hW.1 (by simp [ha, he])
    have hsR : s ∉ R := by
      intro h; exact hW.1 (by simp [ha, h])
    have hcard : r ≤ R.toFinset.card := by rwa [List.toFinset_card_of_nodup hW.2.2]
    obtain ⟨J, hJR, hJcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨[a], R, b, J, rfl, hb, ?_, ?_, hJcard, ?_⟩
    · intro h; exact hW.2.1 (List.mem_toFinset.mp (hJR h))
    · intro h; exact hsR (List.mem_toFinset.mp (hJR h))
    · intro j hj; exact List.mem_toFinset.mp (hJR hj)
  · have hc : r ≤ ((b :: R).toFinset.erase s).card := by
      have hd : ((b :: R).toFinset).card = (b :: R).length := List.toFinset_card_of_nodup (List.nodup_cons.mpr hW.2)
      have hh := Finset.pred_card_le_card_erase (s := (b :: R).toFinset) (a := s)
      simp only [hd, List.length_cons] at hh
      omega
    obtain ⟨J, hJR, hJcard⟩ := Finset.exists_subset_card_eq hc
    refine ⟨[], b :: R, a, J, rfl, ha, ?_, ?_, hJcard, ?_⟩
    · intro h; exact hW.1 (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hJR h)))
    · intro h; exact (Finset.mem_erase.mp (hJR h)).1 rfl
    · intro j hj; exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (hJR hj))

-- If a tuple is bad, all its later-neighbor projections have small product.
theorem bad_neighbor_product {w : C → ℝ} {T : Finset (Tuple k C)} {W l R : List (Fin k)}
    {t : Tuple k C} {i : Fin k} {J : Finset (Fin k)} {r : ℕ} (hw : weightOK w)
    (ht : t ∈ badSet w T W) (hW : W = l ++ i :: R) (hJ : ∀ j ∈ J, j ∈ R)
    (hr : 0 < r) (hcard : J.card = r) (hthreshold : (2/3 : ℝ)^r < mass w T / 2) :
    (∏ j ∈ J, colorMass w (neighbors T i (t i) j)) ≤ (1/3 : ℝ)^r := by
  have ht' := mem_badSet.mp ht
  have hsub : T \ reachSet T W t ⊆ box (restrictBox J fun j => Finset.univ \ neighbors T i (t i) j) := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    apply mem_box.mpr
    intro j
    by_cases hj : j ∈ J
    · simp only [restrictBox, ite_eq_left hj, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hn
      obtain ⟨z, hz, hzi, hzj⟩ := mem_neighbors.mp hn
      apply hy'.2
      refine mem_reachSet.mpr ⟨hy'.1, ?_⟩
      rw [hW]
      exact reach_two_switch ht'.1 hz hy'.1 hzi.symm hzj (hJ j hj)
    · simp [restrictBox, hj]
  have hm := mass_mono hw hsub
  rw [mass_sdiff w (reachSet_subset T W t), mass_restrictBox hw] at hm
  simp only [colorMass_compl hw] at hm
  apply complement_product_bound J (fun j => colorMass w (neighbors T i (t i) j)) r hr hcard
  · intro j _; exact ⟨colorMass_nonneg hw _, colorMass_le_one hw _⟩
  · linarith [ht'.2]

-- The central conditioned bad-set inequality.
theorem bad_fiber_le {w : C → ℝ} {T : Finset (Tuple k C)} {W : List (Fin k)} {r : ℕ}
    (hw : weightOK w) (hW : W.Nodup) (hlen : r + 2 ≤ W.length) (hr : 0 < r)
    (hthreshold : (2/3 : ℝ)^r < mass w T / 2) (s : Fin k) (c : C) :
    fiberMass w s c (badSet w T W) ≤ (1/3 : ℝ)^r := by
  classical
  obtain ⟨l, R, i, J, he, his, hiJ, hsJ, hcard, hJ⟩ := word_select hW hlen s
  let B := (badSet w T W).image fun t => t i
  let A (z : C) (j : Fin k) : Finset C := if j = i then {z} else neighbors T i z j
  let F (z : C) := box (restrictBox (insert i J) (A z))
  have hsub : badSet w T W ⊆ B.biUnion F := by
    intro t ht
    apply Finset.mem_biUnion.mpr
    refine ⟨t i, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    apply mem_box.mpr
    intro j
    by_cases hji : j = i
    · subst j; simp [restrictBox, A]
    · by_cases hj : j ∈ J
      · simp only [restrictBox, Finset.mem_insert, hj, or_true, ite_true, A, ite_eq_right hji]
        exact mem_neighbors.mpr ⟨t, (mem_badSet.mp ht).1, rfl, rfl⟩
      · simp [restrictBox, hji, hj]
  have hF (z : C) (hz : z ∈ B) : fiberMass w s c (F z) ≤ w z * (1/3 : ℝ)^r := by
    obtain ⟨t, ht, hti⟩ := Finset.mem_image.mp hz
    have hN := bad_neighbor_product hw ht he hJ hr hcard hthreshold
    have hs' : s ∉ insert i J := by simpa [Finset.mem_insert, his.symm] using hsJ
    unfold F
    rw [fiber_restrictBox hw _ _ _ _ hs', Finset.prod_insert hiJ]
    have hp : (∏ j ∈ J, colorMass w (A z j)) =
        ∏ j ∈ J, colorMass w (neighbors T i z j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      simp [A, hji]
    rw [hp]
    have hsingle : colorMass w (A z i) = w z := by simp [A, colorMass]
    rw [hsingle]
    exact mul_le_mul_of_nonneg_left (hti ▸ hN) (hw.1 z)
  calc
    fiberMass w s c (badSet w T W) ≤ fiberMass w s c (B.biUnion F) := fiberMass_mono hw hsub s c
    _ ≤ ∑ z ∈ B, fiberMass w s c (F z) := fiberMass_biUnion_le hw s c B F
    _ ≤ ∑ z ∈ B, w z * (1/3 : ℝ)^r := Finset.sum_le_sum hF
    _ = colorMass w B * (1/3 : ℝ)^r := by rw [colorMass, Finset.sum_mul]
    _ ≤ (1/3 : ℝ)^r := by simpa using mul_le_mul_of_nonneg_right (colorMass_le_one hw B) (by positivity : 0 ≤ (1/3 : ℝ)^r)

noncomputable def kernel (w : C → ℝ) (T : Finset (Tuple k C)) (words : Finset (List (Fin k))) : Finset (Tuple k C) :=
  T \ words.biUnion (badSet w T)

omit [Fintype C] in
theorem kernel_subset (w : C → ℝ) (T : Finset (Tuple k C)) (words : Finset (List (Fin k))) :
    kernel w T words ⊆ T := Finset.sdiff_subset

theorem kernel_fiber_loss {w : C → ℝ} {T : Finset (Tuple k C)} {words : Finset (List (Fin k))} {r : ℕ}
    (hw : weightOK w) (hwords : ∀ W ∈ words, W.Nodup ∧ r+2 ≤ W.length) (hr : 0 < r)
    (hthreshold : (2/3 : ℝ)^r < mass w T / 2) (s : Fin k) (c : C) :
    fiberMass w s c (T \ kernel w T words) ≤ (words.card : ℝ) * (1/3 : ℝ)^r := by
  classical
  have hs : T \ kernel w T words ⊆ words.biUnion (badSet w T) := by
    intro t ht
    by_contra hn
    exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ht).1, hn⟩)
  calc
    fiberMass w s c (T \ kernel w T words) ≤ fiberMass w s c (words.biUnion (badSet w T)) := fiberMass_mono hw hs s c
    _ ≤ ∑ W ∈ words, fiberMass w s c (badSet w T W) := fiberMass_biUnion_le hw s c words _
    _ ≤ ∑ _W ∈ words, (1/3 : ℝ)^r := Finset.sum_le_sum fun W hW =>
      bad_fiber_le hw (hwords W hW).1 (hwords W hW).2 hr hthreshold s c
    _ = _ := by simp

omit [Fintype C] in
theorem kernel_good {w : C → ℝ} {T : Finset (Tuple k C)} {words : Finset (List (Fin k))}
    {W : List (Fin k)} {t : Tuple k C} (ht : t ∈ kernel w T words) (hW : W ∈ words) :
    mass w T / 2 < mass w (reachSet T W t) := by
  have hnt : t ∉ badSet w T W := fun hb => (Finset.mem_sdiff.mp ht).2 (Finset.mem_biUnion.mpr ⟨W, hW, hb⟩)
  exact lt_of_not_ge (fun h => hnt (mem_badSet.mpr ⟨(Finset.mem_sdiff.mp ht).1, h⟩))

theorem reach_large_intersect {w : C → ℝ} {T : Finset (Tuple k C)} {a b : List (Fin k)} {x y : Tuple k C}
    (hw : weightOK w) (hy : y ∈ T) (ha : mass w T / 2 < mass w (reachSet T a x))
    (hb : mass w T / 2 < mass w (reachSet T b.reverse y)) : Reach T (a ++ b) x y := by
  classical
  by_contra h
  have hd : Disjoint (reachSet T a x) (reachSet T b.reverse y) := Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
    h (reach_middle rfl hy (mem_reachSet.mp hz₁).2 (mem_reachSet.mp hz₂).2)
  have hsub : reachSet T a x ∪ reachSet T b.reverse y ⊆ T := Finset.union_subset (reachSet_subset T a x) (reachSet_subset T b.reverse y)
  have hm := mass_mono hw hsub
  have hu : mass w (reachSet T a x ∪ reachSet T b.reverse y) =
      mass w (reachSet T a x) + mass w (reachSet T b.reverse y) := by
    unfold mass
    exact Finset.sum_union hd
  rw [hu] at hm
  linarith

-- Connect two kernel tuples through arbitrary unchanged middle coordinates.
theorem kernel_connect {w : C → ℝ} {T : Finset (Tuple k C)} {words : Finset (List (Fin k))}
    {a m b : List (Fin k)} {x y : Tuple k C} (hw : weightOK w)
    (hx : x ∈ kernel w T words) (hy : y ∈ kernel w T words)
    (ha : a ∈ words) (hb : b.reverse ∈ words) : Reach T (a ++ m ++ b) x y := by
  classical
  have hpa := kernel_good hx ha
  have hpb := kernel_good hy hb
  by_contra h
  have hd : Disjoint (reachSet T a x) (reachSet T b.reverse y) := Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
    have hz := mem_reachSet.mp hz₁
    have hz' := mem_reachSet.mp hz₂
    have h₁ : Reach T (a ++ m) x z := reach_join hz.2 (reach_refl hz.1 m)
    have h₂ : Reach T b z y := by simpa using reach_reverse (kernel_subset w T words hy) hz'.2
    exact h (reach_join h₁ h₂)
  have hsub : reachSet T a x ∪ reachSet T b.reverse y ⊆ T := Finset.union_subset (reachSet_subset T a x) (reachSet_subset T b.reverse y)
  have hm := mass_mono hw hsub
  have hu : mass w (reachSet T a x ∪ reachSet T b.reverse y) =
      mass w (reachSet T a x) + mass w (reachSet T b.reverse y) := by
    unfold mass
    exact Finset.sum_union hd
  rw [hu] at hm
  linarith


end LSZTightCycles.ShortCycle
