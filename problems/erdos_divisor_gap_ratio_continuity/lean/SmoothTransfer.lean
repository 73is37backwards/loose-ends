module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace GapRatio
noncomputable section
open Occupancy

/-- This is the stopped smooth-part approximation of Erdős–Tenenbaum
(1983), Proposition 1, pp.135–136 and its explicit construction.
For every requested precision and exceptional density, the stopped
divisor is bounded outside a small set and approximates the statistic
outside another small set. -/
def StoppedApprox (Q:ℕ→ℝ) : Prop :=
  ∀ η δ:ℝ,0<η → 0<δ →
    ∃ (a:ℕ→ℕ) (T:ℕ),
      (∀ n:ℕ,0<n → 0<a n ∧ a n∣n) ∧
      (∀ᶠ N:ℕ in atTop,
        (((Icc 1 N).filter (fun n=>T<a n)).card:ℝ)≤N*(δ/2)) ∧
      (∀ᶠ N:ℕ in atTop,
        (exceptionCount Q (Q∘a) η N:ℝ)≤N*(δ/2))

/-- If a divisor a of n is at most y, all of its prime powers occur in
the deterministic y-smooth part of n. -/
theorem divisor_dvd_smoothAt (a n y:ℕ) (ha:0<a) (hn:0<n)
    (had:a∣n) (hay:a≤y) :
    a∣smoothAt y n := by
  have hf := (Nat.factorization_le_iff_dvd ha.ne' hn.ne').2 had
  have hs : a.primeFactors⊆y.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors hp)).trans hay,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [Nat.prod_primeFactors_pow_factorization ha.ne']
  change (∏ p∈a.primeFactors,p^a.factorization p)∣(∏ p∈y.primesLE,p^n.factorization p)
  apply dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun p _=>pow_dvd_pow _ (hf p)))
  exact Finset.prod_dvd_prod_of_subset _ _ _ hs

theorem smoothAt_dvd (y n:ℕ) (hn:0<n) : smoothAt y n∣n := by
  rw [smoothAt_eq_smoothPart]
  exact smoothPart_dvd (fun p:y.primesLE=>p.val) (fun p=>Nat.prime_of_mem_primesLE p.property)
    Subtype.val_injective n hn

theorem smoothAt_pos (y n:ℕ) : 0<smoothAt y n := by
  unfold smoothAt
  exact Finset.prod_pos (fun p hp=>pow_pos (Nat.prime_of_mem_primesLE hp).pos _)

/-- Monotonicity removes the random stopping time in the published
approximation: every deterministic sufficiently large cutoff works. -/
theorem deterministic_approx (Q:ℕ→ℝ)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (hStop:StoppedApprox Q) :
    ∀ η δ:ℝ,0<η → 0<δ → ∀ K:ℕ,∃ y≥K,∀ᶠ N in atTop,
      (exceptionCount Q (fun n=>Q (smoothAt y n)) η N:ℝ)≤N*δ := by
  intro η δ hη hδ K
  obtain ⟨a,T,ha,hbig,hbad⟩:=hStop η δ hη hδ
  let y:=max K T
  refine ⟨y,le_max_left _ _,?_⟩
  filter_upwards [hbig,hbad] with N hN hN'
  let S:=Icc 1 N
  let E:=S.filter (fun n=>T<a n)
  let F:=S.filter (fun n=>η < |Q n-Q (a n)|)
  have H : S.filter (fun n=>η < |Q n-Q (smoothAt y n)|)⊆E∪F := by
    intro n h
    obtain ⟨hS,hbad'⟩:=mem_filter.mp h
    have hn : 0<n := by have :=(mem_Icc.mp hS).1;omega
    by_cases hT:T<a n
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,hT⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hS,?_⟩
      obtain ⟨ha0,had⟩:=ha n hn
      have hY : a n≤y := (le_of_not_gt hT).trans (le_max_right _ _)
      have hd:=divisor_dvd_smoothAt (a n) n y ha0 hn had hY
      have h1:=hanti (smoothAt y n) n (smoothAt_pos _ _) hn (smoothAt_dvd y n hn)
      have h2:=hanti (a n) (smoothAt y n) ha0 (smoothAt_pos _ _) hd
      rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hbad'
      rw [abs_of_nonpos (sub_nonpos.mpr (hanti (a n) n ha0 hn had))]
      linarith
  have hcard:= (Finset.card_le_card H).trans (Finset.card_union_le E F)
  have hcard' : ((S.filter (fun n=>η < |Q n-Q (smoothAt y n)|)).card:ℝ)≤(E.card:ℝ)+F.card := by
    exact_mod_cast hcard
  change _ ≤ (N:ℝ)*δ
  change (E.card:ℝ)≤N*(δ/2) at hN
  change (F.card:ℝ)≤N*(δ/2) at hN'
  have := hcard'.trans (add_le_add hN hN')
  change ((S.filter (fun n=>η < |Q n-Q (smoothAt y n)|)).card:ℝ)≤_
  linarith

def cutoffStat (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) (y:ℕ) (v:ℕ→ℕ) : ℝ :=
  Q (cutoffModel e y v)

def limitStat (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : ℝ :=
  ⨅ y:ℕ,cutoffStat Q e y v

theorem cutoffStat_anti (Q:ℕ→ℝ)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Antitone (fun y=>cutoffStat Q e y v) := by
  intro a b hab
  obtain ⟨he,_,_⟩:=cutoff_prefix_split e a b v hab
  exact hanti _ _ (cutoffModel_pos _ _ _) (cutoffModel_pos _ _ _) ⟨_,he⟩

theorem cutoffStat_tendsto (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) :
    Tendsto (fun y=>cutoffStat Q e y v) atTop (𝓝 (limitStat Q e v)) :=
  tendsto_atTop_ciInf (cutoffStat_anti Q hanti e v) ⟨0,fun _ ⟨_,hy⟩=>hy ▸ hQ _⟩

theorem cutoffStat_measurable (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) (y:ℕ) :
    Measurable (cutoffStat Q e y) :=
  (measurable_of_countable Q).comp (cutoffModel_measurable e y)

theorem limitStat_measurable (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) :
    Measurable (limitStat Q e) := Measurable.iInf (cutoffStat_measurable Q e)

theorem limitStat_nonneg (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) : 0≤limitStat Q e v :=
  le_of_tendsto_of_tendsto tendsto_const_nhds (cutoffStat_tendsto Q hQ hanti e v)
    (Eventually.of_forall (fun _=>hQ _))

theorem cutoff_stat_law (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) (y:ℕ) (f:ℝ→ℝ) (B:ℝ)
    (hB:0<B) (hf:∀ x,|f x|≤B) :
    Tendsto (naturalAverage (fun n=>f (Q (smoothAt y n)))) atTop
      (𝓝 (∫ v,f (cutoffStat Q e y v) ∂fullModel e)) := by
  let P:=y.primesLE
  let p:P→ℕ:=Subtype.val
  have hp:∀ i:P,(p i).Prime := fun i=>Nat.prime_of_mem_primesLE i.property
  have H := finite_smooth_law p hp Subtype.val_injective (f∘Q) B hB (fun n=>hf _)
  have he : (∫ v,f (cutoffStat Q e y v) ∂fullModel e) =
      ∫ k,f (Q (smoothModel p k)) ∂geometricPrimeModel p (fun i=>(hp i).two_le) := by
    let r:=primeRestrict e P (fun _ hp=>Nat.prime_of_mem_primesLE hp)
    let g : (P→ℕ)→ℝ:=fun k=>f (Q (smoothModel p k))
    have hg : Measurable g := measurable_of_countable _
    have hr : Measurable r := measurable_primeRestrict _ _ _
    have H := integral_map (μ:=fullModel e) hr.aemeasurable (f:=g) hg.aestronglyMeasurable
    rw [show (fullModel e).map r=geometricPrimeModel p (fun i=>(hp i).two_le) from geometric_restrict_law _ _ _] at H
    change (∫ v,f (cutoffStat Q e y v) ∂fullModel e) = ∫ k,g k ∂geometricPrimeModel p (fun i=>(hp i).two_le)
    rw [H]
    apply integral_congr_ae
    exact ae_of_all _ (fun v=>by
      change f (Q (cutoffModel e y v))=f (Q (smoothModel p (r v)))
      rw [cutoffModel_eq_smoothModel])
  rw [he]
  change Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,f (Q (smoothAt y n)))/(N:ℝ)) atTop
    (𝓝 (∫ k,f (Q (smoothModel p k)) ∂geometricPrimeModel p (fun i=>(hp i).two_le)))
  simp_rw [smoothAt_eq_smoothPart]
  exact H

theorem stat_means_converge (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (e:ℕ≃Nat.Primes) (f:ℝ→ℝ) (hf:Continuous f)
    (B:ℝ) (hB:∀ x,|f x|≤B) :
    Tendsto (fun y=>∫ v,f (cutoffStat Q e y v) ∂fullModel e) atTop
      (𝓝 (∫ v,f (limitStat Q e v) ∂fullModel e)) := by
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro j
    exact (hf.measurable.comp (cutoffStat_measurable Q e j)).aestronglyMeasurable
  · exact integrable_const _
  · intro j
    exact ae_of_all _ (by simpa only [Real.norm_eq_abs] using fun v=>hB (cutoffStat Q e j v))
  · exact ae_of_all _ (fun v=>hf.continuousAt.tendsto.comp (cutoffStat_tendsto Q hQ hanti e v))

def statLaw (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) : Measure ℝ :=
  (fullModel e).map (limitStat Q e)

instance statLaw_probability (Q:ℕ→ℝ) (e:ℕ≃Nat.Primes) : IsProbabilityMeasure (statLaw Q e) :=
  (Measure.isProbabilityMeasure_map_iff (limitStat_measurable Q e).aemeasurable).2 inferInstance

theorem stat_bounded_lip_law (Q:ℕ→ℝ) (hQ:∀ n,0≤Q n)
    (hanti:∀ a n:ℕ,0<a → 0<n → a∣n → Q n≤Q a)
    (hStop:StoppedApprox Q) (e:ℕ≃Nat.Primes) :
    BoundedLipLaw Q (statLaw Q e) := by
  intro f L B hL hB hLip hbound
  have hf : Continuous f := (show LipschitzWith ⟨L,hL⟩ f from
    lipschitzWith_iff_dist_le_mul.mpr (fun x y=>by rw [Real.dist_eq,Real.dist_eq];exact hLip x y)).continuous
  rw [statLaw,integral_map (limitStat_measurable Q e).aemeasurable hf.measurable.aestronglyMeasurable]
  apply approximate_means_limit Q (fun y n=>Q (smoothAt y n)) f L B hL hB.le hLip hbound
    (fun y=>∫ v,f (cutoffStat Q e y v) ∂fullModel e)
  · exact deterministic_approx Q hanti hStop
  · intro y
    exact cutoff_stat_law Q e y f B hB hbound
  · exact stat_means_converge Q hQ hanti e f hf B hbound

end
end GapRatio

#print axioms GapRatio.deterministic_approx
#print axioms GapRatio.stat_bounded_lip_law

