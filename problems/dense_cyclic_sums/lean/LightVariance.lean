module

public import problems.dense_cyclic_sums.lean.ClusterSampling

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G A : Type*} [Fintype G] [DecidableEq G] [Fintype A]

lemma sum_cluster_fibers (cls : G → G) (f : G → ℝ) :
    ∑ c : G, ∑ z ∈ univ.filter (fun z => cls z = c), f z = ∑ z : G, f z := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp

omit [DecidableEq G] in
lemma ratio_bound (a b s t η : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 < η)
    (hs : η ≤ s) (ht : η ≤ t) : a/(s*t) ≤ b/η^2 := by
  have hst : 0 < s*t := mul_pos (hη.trans_le hs) (hη.trans_le ht)
  have hη2 : 0 < η^2 := sq_pos_of_pos hη
  have hh : η^2 ≤ s*t := by rw [pow_two]; exact mul_le_mul hs ht hη.le (hη.trans_le hs).le
  have hb : 0 ≤ b := ha.trans hab
  apply (div_le_div_iff₀ hst hη2).mpr
  exact (mul_le_mul_of_nonneg_right hab hη2.le).trans (mul_le_mul_of_nonneg_left hh hb)

/-- After fixing its own cluster, the light load at a location is a sum of
independent bounded contributions from other clusters. -/
theorem location_overrun (L : G → FinLaw A) (cls : G → G) (own : G)
    (η s b : ℝ) (B : ℕ) (q : G → ℝ) (r : G → ℝ)
    (f : (G → A) → ℝ) (g : G → (G → A) → ℝ)
    (hη : 0 < η) (hs : η ≤ s) (hr : ∀ z, η ≤ r z)
    (hq0 : ∀ z, 0 ≤ q z) (hqb : ∀ z, q z ≤ b) (hb : 0 ≤ b)
    (hqsum : ∑ z, q z ≤ s) (hqoff : ∀ z, cls z = own → q z = 0)
    (hB : ∀ c, (univ.filter (fun z => cls z = c)).card ≤ B)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) (hfdep : dependsOn ({own}:Finset G) f)
    (hg0 : ∀ z ω, 0 ≤ g z ω) (hg1 : ∀ z ω, g z ω ≤ 1)
    (hgdep : ∀ z, dependsOn ({cls z}:Finset G) (g z))
    (hge : ∀ z, (productLaw L).expect (g z) = r z) :
    (productLaw L).expect (fun ω => max ((∑ z, q z/(s*r z)*f ω*g z ω)-1) 0) ≤
      Real.sqrt ((B:ℝ)*b/η^2) := by
  classical
  let P := productLaw L
  apply expect_le_of_sections L own _ _
  intro a
  let f0 := f (fun _ => a)
  have hf0non : 0 ≤ f0 := hf0 _
  have hf0le : f0 ≤ 1 := hf1 _
  let F : G → (G → A) → ℝ := fun z ω => q z/(s*r z)*f0*g z ω
  have hsection (ω : G → A) :
      (∑ z, q z/(s*r z)*f (Function.update ω own a)*g z (Function.update ω own a)) = ∑ z, F z ω := by
    apply sum_congr rfl
    intro z _
    have he : f (Function.update ω own a) = f0 := hfdep _ _ (by
      intro c hc
      have hc' : c=own := mem_singleton.mp hc
      subst c
      simp)
    rw [he]
    by_cases hz : cls z=own
    · simp [F, hqoff z hz]
    · have hgeq : g z (Function.update ω own a) = g z ω := hgdep z _ _ (by
        intro c hc
        have hc' : c=cls z := mem_singleton.mp hc
        subst c
        simp [Function.update_of_ne hz])
      simp only [F, hgeq]
  simp_rw [hsection]
  have hF0 (z : G) (ω : G → A) : 0 ≤ F z ω := by
    have hpos : 0 < s*r z := mul_pos (hη.trans_le hs) (hη.trans_le (hr z))
    exact mul_nonneg (mul_nonneg (div_nonneg (hq0 z) hpos.le) hf0non) (hg0 z ω)
  have hF1 (z : G) (ω : G → A) : F z ω ≤ b/η^2 := by
    have hpos : 0 < s*r z := mul_pos (hη.trans_le hs) (hη.trans_le (hr z))
    have hnon : 0 ≤ q z/(s*r z) := div_nonneg (hq0 z) hpos.le
    calc
      _ ≤ q z/(s*r z)*f0*1 := mul_le_mul_of_nonneg_left (hg1 z ω) (mul_nonneg hnon hf0non)
      _ ≤ q z/(s*r z) := by rw [mul_one]; exact mul_le_of_le_one_right hnon hf0le
      _ ≤ _ := ratio_bound (q z) b s (r z) η (hq0 z) (hqb z) hη hs (hr z)
  have hmean : P.expect (fun ω => ∑ z, F z ω) ≤ 1 := by
    rw [P.expect_sum]
    have he (z : G) : P.expect (F z) = (q z/s)*f0 := by
      change P.expect (fun ω => (q z/(s*r z)*f0)*g z ω) = _
      rw [P.expect_const_mul, hge z]
      have hs0 : s ≠ 0 := (hη.trans_le hs).ne'
      have hr0 : r z ≠ 0 := (hη.trans_le (hr z)).ne'
      field_simp
    simp_rw [he]
    rw [← sum_mul, ← sum_div]
    have hsum : (∑ z, q z)/s ≤ 1 := (div_le_iff₀ (hη.trans_le hs)).mpr (by simpa using hqsum)
    have hnon : 0 ≤ (∑ z, q z)/s := div_nonneg (sum_nonneg fun z _ => hq0 z) (hη.trans_le hs).le
    exact (mul_le_of_le_one_right hnon hf0le).trans hsum
  let T (c : G) (ω : G → A) := ∑ z ∈ univ.filter (fun z => cls z = c), F z ω
  have hTsum (ω : G → A) : ∑ c, T c ω = ∑ z, F z ω := sum_cluster_fibers cls _
  have hTdep (c : G) : dependsOn ({c}:Finset G) (T c) := by
    intro ω ω' ha
    apply sum_congr rfl
    intro z hz
    have hcz : cls z=c := (mem_filter.mp hz).2
    have hgg := hgdep z ω ω' (by
      intro j hj
      have hj' : j=cls z := mem_singleton.mp hj
      apply ha
      simp [hj', hcz])
    simp [F, hgg]
  have hT0 (c : G) (ω : G → A) : 0 ≤ T c ω := sum_nonneg (fun z _ => hF0 z ω)
  have hT1 (c : G) (ω : G → A) : T c ω ≤ (B:ℝ)*b/η^2 := by
    calc
      _ ≤ ∑ _z ∈ univ.filter (fun z => cls z=c), b/η^2 := sum_le_sum (fun z _ => hF1 z ω)
      _ ≤ (B:ℝ)*(b/η^2) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB c) (div_nonneg hb (sq_nonneg _))
      _ = _ := by ring
  have hcov (i j : G) (hij : i≠j) : P.covariance (T i) (T j)=0 :=
    covariance_of_disjoint L (hTdep i) (hTdep j) (by simp [hij])
  have hvar := P.variance_sum_le_of_uncorrelated Finset.univ T ((B:ℝ)*b/η^2)
    (fun i _ j _ hij => hcov i j hij) (fun c _ => hT0 c) (fun c _ => hT1 c)
  simp_rw [hTsum] at hvar
  have hnonb : 0 ≤ (B:ℝ)*b/η^2 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) (sq_nonneg _)
  have hv : P.variance (fun ω => ∑ z, F z ω) ≤ (B:ℝ)*b/η^2 :=
    hvar.trans (mul_le_of_le_one_right hnonb hmean)
  exact (P.expect_overrun_le_sqrt _ 1 hmean).trans (Real.sqrt_le_sqrt hv)

variable [AddCommGroup G]

lemma translated_fiber_card (cls : G → G) (B : ℕ)
    (hB : ∀ c, (univ.filter (fun z => cls z=c)).card≤B) (a c : G) :
    (univ.filter (fun z => cls (a+z)=c)).card≤B := by
  apply le_trans _ (hB c)
  apply card_le_card_of_injOn (fun z => a+z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  · intro z _ z' _ h
    exact add_left_cancel h

/-- A fixed indexed copy has at most four cluster fibers of dependent summands
for each edge term. This is a true covariance calculation, not joint independence. -/
theorem copy_overrun (L : G → FinLaw A) (cls : G → G) (a : G) (B : ℕ) (b : ℝ)
    (f : G → (G → A) → ℝ) (hb : 0 ≤ b)
    (hB : ∀ c, (univ.filter (fun z => cls z=c)).card≤B)
    (hf0 : ∀ y ω, 0 ≤ f y ω) (hf1 : ∀ y ω, f y ω ≤ b)
    (hdep : ∀ y, dependsOn ({cls y, cls (a+y)}:Finset G) (f y))
    (hmean : (productLaw L).expect (fun ω => ∑ y, f y ω) ≤ 1) :
    (productLaw L).expect (fun ω => max ((∑ y, f y ω)-1) 0) ≤
      Real.sqrt ((Fintype.card G:ℝ)*(4*(B:ℝ))*b^2) := by
  classical
  let P := productLaw L
  let D (y : G) : Finset G :=
    ((univ.filter (fun z => cls z=cls y) ∪ univ.filter (fun z => cls z=cls (a+y))) ∪
      univ.filter (fun z => cls (a+z)=cls y)) ∪ univ.filter (fun z => cls (a+z)=cls (a+y))
  have hD (y : G) : (D y).card ≤ 4*B := by
    have h₁ := hB (cls y)
    have h₂ := hB (cls (a+y))
    have h₃ := translated_fiber_card cls B hB a (cls y)
    have h₄ := translated_fiber_card cls B hB a (cls (a+y))
    dsimp [D]
    have h₅ := card_union_le (univ.filter (fun z => cls z=cls y)) (univ.filter (fun z => cls z=cls (a+y)))
    have h₆ := card_union_le (univ.filter (fun z => cls z=cls y) ∪ univ.filter (fun z => cls z=cls (a+y)))
      (univ.filter (fun z => cls (a+z)=cls y))
    have h₇ := card_union_le ((univ.filter (fun z => cls z=cls y) ∪ univ.filter (fun z => cls z=cls (a+y))) ∪
      univ.filter (fun z => cls (a+z)=cls y)) (univ.filter (fun z => cls (a+z)=cls (a+y)))
    omega
  have hcov0 (y z : G) (hz : z ∉ D y) : P.covariance (f y) (f z)=0 := by
    apply covariance_of_disjoint L (hdep y) (hdep z)
    rw [disjoint_left]
    intro c hc hc'
    apply hz
    simp only [D, mem_union, mem_filter, mem_univ, true_and]
    simp only [mem_insert, mem_singleton] at hc hc'
    rcases hc with h | h <;> rcases hc' with h' | h' <;> grind
  have hcov1 (y z : G) : P.covariance (f y) (f z) ≤ b^2 := by
    simpa only [pow_two] using P.covariance_le (hf0 y) (hf1 y) (hf0 z) (hf1 z) hb
  have hv := P.variance_sum_le_sparse_covariance (Finset.univ : Finset G) f D (4*B) (b^2)
    (sq_nonneg _) (fun y _ => hD y) (fun y _ z _ hz => hcov0 y z hz)
    (fun y _ z _ _ => hcov1 y z)
  apply (P.expect_overrun_le_sqrt _ 1 hmean).trans
  apply Real.sqrt_le_sqrt
  simpa only [card_univ, Nat.cast_mul, Nat.cast_ofNat] using hv

end DenseCyclicSums
