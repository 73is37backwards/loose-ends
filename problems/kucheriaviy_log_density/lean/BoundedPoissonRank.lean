module
public import problems.kucheriaviy_log_density.lean.PoissonResidualProduct

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Filter
open scoped Topology

/-- Every value of a nonnegative probability mass function is at most one. -/
theorem pmf_value_le_one {f : ℕ→ℝ} (hf : IsPMF f) (k : ℕ) : f k≤1 := by
  have h := hf.2.summable.sum_le_tsum ({k}:Finset ℕ) (fun n _=>hf.1 n)
  simpa [hf.2.tsum_eq] using h

private theorem pmf_offzero_hasSum {R : ℕ→ℝ} (hR : IsPMF R) :
    HasSum (fun j=>if j=0 then (0:ℝ) else R j) (1-R 0) := by
  convert hR.2.sub (hasSum_ite_eq (0:ℕ) (R 0)) using 1
  funext j
  by_cases hj : j=0 <;> simp [hj]

/-- Adding an independent residual changes each probability by at most its
mass outside zero. This finite-lattice estimate is uniform in the rank. -/
theorem conv_close_to_base {f R : ℕ→ℝ} (hf : IsPMF f) (hR : IsPMF R) (k : ℕ) :
    |conv f R k-f k|≤1-R 0 := by
  let shift : ℕ→ℝ := fun j=>if j≤k then f (k-j) else 0
  let A : ℕ→ℝ := fun j=>shift j*R j
  have hA : HasSum A (conv f R k) := by
    have hh : ∀ j ∉ range (k+1), A j=0 := by
      intro j hj
      have hn : ¬j≤k := by simpa [mem_range] using hj
      simp [A,shift,hn]
    have hs : HasSum A (∑ j∈range (k+1),A j) := hasSum_sum_of_ne_finset_zero hh
    convert hs using 1
    unfold conv
    apply sum_congr rfl
    intro j hj
    simp [A,shift,Nat.le_of_lt_succ (mem_range.mp hj)]
  have hB := hR.2.mul_left (f k)
  rw [mul_one] at hB
  have hd := hA.sub hB
  rw [←Real.norm_eq_abs]
  apply hd.norm_le_of_bounded (pmf_offzero_hasSum hR)
  intro j
  simp only [A,Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg (hR.1 j)]
  by_cases hj : j=0
  · simp [hj,shift]
  · have hs0 : 0≤shift j := by by_cases h : j≤k <;> simp [shift,h,hf.1]
    have hs1 : shift j≤1 := by by_cases h : j≤k <;> simp [shift,h,pmf_value_le_one hf]
    have ha : |shift j-f k|≤1 := abs_le.mpr ⟨by linarith [hf.1 k,pmf_value_le_one hf k],by linarith [hf.1 k,pmf_value_le_one hf k]⟩
    simpa [hj] using mul_le_mul_of_nonneg_right ha (hR.1 j)

/-- The probability of a nonzero residual is bounded by its first moment. -/
theorem pmf_offzero_le_moment {R : ℕ→ℝ} (hR : IsPMF R) (hmR : MomentFinite R) :
    1-R 0≤moment R := by
  have hC := pmf_offzero_hasSum hR
  rw [←hC.tsum_eq]
  unfold moment
  exact hC.summable.tsum_le_tsum (fun j=>by
    by_cases hj : j=0
    · simp [hj]
    · have h1 : (1:ℝ)≤j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
      simpa [hj] using mul_le_mul_of_nonneg_right h1 (hR.1 j)) hmR

theorem poissonPMF_zero_value (a : ℝ) : poissonPMF a 0=Real.exp (-a) := by
  simp [poissonPMF,expCoeff]

/-- The semigroup law gives uniform continuity of the entire Poisson PMF,
without any truncation or local central limit theorem. -/
theorem poisson_uniform_lipschitz {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (k : ℕ) :
    |poissonPMF a k-poissonPMF b k|≤|a-b| := by
  have horder (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
      |poissonPMF y k-poissonPMF x k|≤y-x := by
    have h := conv_close_to_base (poissonPMF_isPMF hx) (poissonPMF_isPMF (sub_nonneg.mpr hxy)) k
    rw [conv_poisson,show x+(y-x)=y by ring,poissonPMF_zero_value] at h
    exact h.trans (by linarith [Real.add_one_le_exp (-(y-x))])
  rcases le_total a b with h|h
  · rw [abs_sub_comm (poissonPMF a k),abs_of_nonpos (sub_nonpos.mpr h)]
    convert horder a b ha h using 1
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact horder b a hb h

/-- Uniform error of a finite geometric rank distribution relative to any
Poisson parameter, controlled only by two explicit finite prime sums. -/
theorem normalizedRank_poisson_uniform_bound {d : ℕ} (q : Fin d→ℝ)
    (hq0 : ∀ i,0≤q i) (hq2 : ∀ i,q i≤2/3) {a : ℝ} (ha : 0≤a) (k : ℕ) :
    |normalizedRank q k-poissonPMF a k|≤residualBound*(∑ i,(q i)^2)+|(∑ i,q i)-a| := by
  obtain ⟨R,hR,hmR,hb,he⟩ := normalizedRank_poisson_residual q hq0 hq2
  have hμ : 0≤∑ i,q i := sum_nonneg fun i _=>hq0 i
  have h1 := (conv_close_to_base (poissonPMF_isPMF hμ) hR k).trans (pmf_offzero_le_moment hR hmR)
  rw [he]
  calc
    _≤|conv (poissonPMF (∑ i,q i)) R k-poissonPMF (∑ i,q i) k|+
      |poissonPMF (∑ i,q i) k-poissonPMF a k| := abs_sub_le _ _ _
    _≤_ := add_le_add (h1.trans hb) (poisson_uniform_lipschitz hμ ha k)

/-- Adjoining a geometric coordinate of ratio r adds at most r to the
uniform Poisson error. In the bounded-zT regime this coordinate is prime two. -/
theorem normalizedRank_cons_poisson_uniform_bound {d : ℕ} (q : Fin d→ℝ) {r : ℝ}
    (hr0 : 0≤r) (hr1 : r<1) (hq0 : ∀ i,0≤q i) (hq2 : ∀ i,q i≤2/3)
    {a : ℝ} (ha : 0≤a) (k : ℕ) :
    |normalizedRank (Fin.cons r q) k-poissonPMF a k|≤r+residualBound*(∑ i,(q i)^2)+|(∑ i,q i)-a| := by
  have hq1 : ∀ i,q i<1 := fun i=>by have := hq2 i; linarith
  have hall1 : ∀ i : Fin (d+1), (Fin.cons r q : Fin (d+1)→ℝ) i<1 := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa using hr1
    · simpa using hq1 j
  have he : normalizedRank (Fin.cons r q) k=conv (normalizedRank q) (geomPMF r) k := by
    simpa [Fin.tail] using normalizedRank_cons (Fin.cons r q) hall1 k
  have hf : IsPMF (normalizedRank q) := ⟨normalizedRank_nonneg q hq0 hq1,normalizedRank_hasSum q hq0 hq1⟩
  have h1 : |conv (normalizedRank q) (geomPMF r) k-normalizedRank q k|≤r := by
    have hh := conv_close_to_base hf (geomPMF_isPMF hr0 hr1) k
    simpa [geomPMF] using hh
  rw [he]
  calc
    _≤|conv (normalizedRank q) (geomPMF r) k-normalizedRank q k|+
      |normalizedRank q k-poissonPMF a k| := abs_sub_le _ _ _
    _≤r+(residualBound*(∑ i,(q i)^2)+|(∑ i,q i)-a|) := add_le_add h1 (normalizedRank_poisson_uniform_bound q hq0 hq2 ha k)
    _=_ := by ring

/-- Uniform convergence of the moving rank law in the bounded Poisson regime. -/
theorem normalizedRank_cons_poisson_uniform (d : ℕ→ℕ) (q : ∀ N, Fin (d N)→ℝ) (r : ℕ→ℝ)
    {a : ℝ} (ha : 0≤a)
    (hrdom : ∀ᶠ N in atTop,0≤r N ∧ r N<1)
    (hqdom : ∀ᶠ N in atTop,∀ i,0≤q N i ∧ q N i≤2/3)
    (hr : Tendsto r atTop (𝓝 0))
    (hμ : Tendsto (fun N=>∑ i,q N i) atTop (𝓝 a))
    (hsq : Tendsto (fun N=>∑ i,(q N i)^2) atTop (𝓝 0)) :
    ∀ ε>0, ∀ᶠ N in atTop,∀ k, |normalizedRank (Fin.cons (r N) (q N)) k-poissonPMF a k|<ε := by
  have hab : Tendsto (fun N=>|(∑ i,q N i)-a|) atTop (𝓝 0) := by
    simpa using (hμ.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ=>a) atTop (𝓝 a))).abs
  have hErr : Tendsto (fun N=>r N+residualBound*(∑ i,(q N i)^2)+|(∑ i,q N i)-a|) atTop (𝓝 0) := by
    simpa using (hr.add (hsq.const_mul residualBound)).add hab
  intro ε hε
  filter_upwards [hrdom,hqdom,(Metric.tendsto_nhds.mp hErr) ε hε] with N hrN hqN he k
  rw [Real.dist_eq,sub_zero] at he
  exact (normalizedRank_cons_poisson_uniform_bound (q N) hrN.1 hrN.2
    (fun i=>(hqN i).1) (fun i=>(hqN i).2) ha k).trans_lt ((le_abs_self _).trans_lt he)

/-- A nonnegative summable law with a positive value at zero has a positive
maximum attained at a finite rank. -/
theorem pmf_exists_mode {f : ℕ→ℝ} (hf : IsPMF f) (h0 : 0<f 0) :
    ∃ k,0<f k ∧ ∀ j,f j≤f k := by
  classical
  have ht := hf.2.summable.tendsto_atTop_zero
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 (f 0) h0)
  let S := (range (K+1)).image f
  have hS : S.Nonempty := ⟨f 0,mem_image.mpr ⟨0,mem_range.mpr (Nat.zero_lt_succ K),rfl⟩⟩
  obtain ⟨k,hk,hke⟩ := mem_image.mp (max'_mem S hS)
  have hmax (j : ℕ) (hj : j≤K) : f j≤f k := by
    rw [hke]
    exact le_max' S _ (mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
  have hzero := hmax 0 (Nat.zero_le K)
  refine ⟨k,h0.trans_le hzero,?_⟩
  intro j
  by_cases hj : j≤K
  · exact hmax j hj
  · exact (hK j (by omega)).le.trans hzero

/-- The limiting positive Poisson peak, stated as a literal supremum. -/
def poissonPeak (a : ℝ) : ℝ := sSup (Set.range (poissonPMF a))

theorem poissonPeak_attained {a : ℝ} (ha : 0≤a) :
    ∃ k,0<poissonPeak a ∧ poissonPMF a k=poissonPeak a ∧ ∀ j,poissonPMF a j≤poissonPeak a := by
  have h0 : 0<poissonPMF a 0 := by rw [poissonPMF_zero_value]; positivity
  obtain ⟨k,hpos,hmax⟩ := pmf_exists_mode (poissonPMF_isPMF ha) h0
  have hg : IsGreatest (Set.range (poissonPMF a)) (poissonPMF a k) := by
    refine ⟨⟨k,rfl⟩,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := hx
    rw [←hj]
    exact hmax j
  have he : poissonPeak a=poissonPMF a k := hg.csSup_eq
  exact ⟨k,he.symm ▸ hpos,he.symm,fun j=>he.symm ▸ hmax j⟩

/-- A fixed mode gives the matching lower local mass, while the same peak
uniformly bounds every other rank in the bounded Poisson regime. -/
theorem normalizedRank_cons_poisson_peak (d : ℕ→ℕ) (q : ∀ N, Fin (d N)→ℝ) (r : ℕ→ℝ)
    {a : ℝ} (ha : 0≤a)
    (hrdom : ∀ᶠ N in atTop,0≤r N ∧ r N<1)
    (hqdom : ∀ᶠ N in atTop,∀ i,0≤q N i ∧ q N i≤2/3)
    (hr : Tendsto r atTop (𝓝 0))
    (hμ : Tendsto (fun N=>∑ i,q N i) atTop (𝓝 a))
    (hsq : Tendsto (fun N=>∑ i,(q N i)^2) atTop (𝓝 0)) :
    ∃ k,0<poissonPeak a ∧ ∀ ε>0,∀ᶠ N in atTop,
      (∀ j,normalizedRank (Fin.cons (r N) (q N)) j≤poissonPeak a+ε) ∧
        poissonPeak a-ε≤normalizedRank (Fin.cons (r N) (q N)) k := by
  obtain ⟨k,hpos,hk,hmax⟩ := poissonPeak_attained ha
  refine ⟨k,hpos,?_⟩
  intro ε hε
  filter_upwards [normalizedRank_cons_poisson_uniform d q r ha hrdom hqdom hr hμ hsq ε hε] with N hN
  constructor
  · intro j
    have h := (abs_lt.mp (hN j)).2
    linarith [hmax j]
  · have h := (abs_lt.mp (hN k)).1
    linarith

end
end Kucheriaviy.WeightedSperner
