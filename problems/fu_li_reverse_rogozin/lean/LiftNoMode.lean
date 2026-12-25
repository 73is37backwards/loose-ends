module

public import problems.fu_li_reverse_rogozin.lean.LCTruncate
public import problems.fu_li_reverse_rogozin.lean.SplitPeak

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real Metric
open scoped ENNReal MeasureTheory Topology

theorem interior_compact_interval_mass {f:ℝ→ℝ} (hf:Measurable f) (hn:∀x,0≤f x)
    (hi:Integrable f) (h1:∫x,f x=1) (hLC:LogConcave f) {x:ℝ}
    (hx:x∈interior (posSupport f)) {t:ℝ} (_ht:0≤t) (ht1:t<1) :
    ∃ l r:ℝ, l≤r ∧ x∈Icc l r ∧ Icc l r⊆interior (posSupport f) ∧ t<∫y in Icc l r,f y := by
  let μ:=densityMeasure f
  let _ : IsProbabilityMeasure μ := density_probability hi hn h1
  let s:=interior (posSupport f)
  have hmass:μ s=1:=density_interior_univ hf hn hi h1 hLC
  have H : ENNReal.ofReal t < μ s := by rw [hmass,←ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht1
  obtain ⟨K,hK,comp,hKmass⟩:=isOpen_interior.exists_lt_isCompact (μ:=μ) H
  let K' := insert x K
  have comp' : IsCompact K' := comp.insert x
  have ne' : K'.Nonempty := ⟨x,mem_insert _ _⟩
  have hK' : K'⊆s := insert_subset hx hK
  let l:=sInf K'; let r:=sSup K'
  have hl:l∈K' := comp'.sInf_mem ne'
  have hr:r∈K' := comp'.sSup_mem ne'
  have hsub:K'⊆Icc l r:=fun y hy=>⟨csInf_le comp'.bddBelow hy,le_csSup comp'.bddAbove hy⟩
  have hxc:=hsub (mem_insert x K)
  have hlr := hxc.1.trans hxc.2
  have hI : Icc l r⊆s := (posSupport_convex hLC).interior.ordConnected.out (hK' hl) (hK' hr)
  have hmassI : ENNReal.ofReal t < μ (Icc l r) := hKmass.trans_le (measure_mono ((subset_insert x K).trans hsub))
  have hα : μ (Icc l r) = ENNReal.ofReal (∫ y in Icc l r,f y) := by
    unfold μ densityMeasure
    rw [withDensity_apply _ measurableSet_Icc,←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  rw [hα] at hmassI
  refine ⟨l,r,hlr,hxc,hI,?_⟩
  by_contra! h
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hmassI

theorem convCopies_finite (μ:Measure ℝ) [IsFiniteMeasure μ] (m:ℕ) :
    IsFiniteMeasure (convCopies μ m) := by
  induction m with
  | zero => exact ‹IsFiniteMeasure μ›
  | succ m ih => rw [convCopies]; infer_instance

theorem convCopies_mono {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h:μ≤ν) (m:ℕ) :
    convCopies μ m ≤ convCopies ν m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [convCopies,convCopies]
    unfold conv
    exact Measure.map_mono (Measure.prod_mono ih h) (by fun_prop)

theorem convCopies_smul (μ:Measure ℝ) [IsFiniteMeasure μ] (c:ℝ≥0∞) (hc:c≠⊤) (m:ℕ) :
    convCopies (c • μ) m=c^(m+1) • convCopies μ m := by
  have : IsFiniteMeasure (c • μ) := ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top IsFiniteMeasure.measure_univ_lt_top⟩
  induction m with
  | zero => simp [convCopies]
  | succ m ih =>
    rw [convCopies,ih,convCopies]
    let _ := convCopies_finite μ m
    rw [Measure.conv_smul_left,Measure.conv_smul_right,smul_smul,show c^(m+1+1)=c^(m+1)*c from pow_succ _ _]

theorem density_truncation_domination {f:ℝ→ℝ} (hf:Measurable f) (_hn:∀x,0≤f x) {l r α:ℝ} (hα:0<α) :
    ENNReal.ofReal α • densityMeasure (fun x=>(Icc l r).indicator f x/α) ≤ densityMeasure f := by
  unfold densityMeasure
  rw [←withDensity_smul (ENNReal.ofReal α) (((hf.indicator measurableSet_Icc).div_const α).ennreal_ofReal)]
  apply withDensity_mono
  apply ae_of_all
  intro x
  by_cases hx:x∈Icc l r
  · simp only [Pi.smul_apply,smul_eq_mul,indicator_of_mem hx]
    rw [←ENNReal.ofReal_mul hα.le]
    have H:α*(f x/α)=f x:=by field_simp [hα.ne']
    rw [H]
  · simp [hx]

/-- Lift an inequality already proved for all actual-mode densities to all
integrable normalized log-concave densities, even if the input's particular
pointwise representative does not attain its supremum at its support endpoint. -/
theorem lift_iid_no_mode (m:ℕ)
    (sharp : ∀ (d:ModeDensity) (C:ℝ), 0≤C → convCopies (densityMeasure d.f) m≤ENNReal.ofReal C • volume →
      d.M*gammaPeak m≤C)
    {f:ℝ→ℝ} (hf:Measurable f) (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1)
    (hLC:LogConcave f) {C:ℝ} (hC:0≤C) (hdom:convCopies (densityMeasure f) m≤ENNReal.ofReal C • volume) :
    ∀ x, f x*gammaPeak m≤C := by
  let μ:=densityMeasure f
  let _ : IsProbabilityMeasure μ:=density_probability hi hn h1
  have hInterior (x:ℝ) (hx:x∈interior (posSupport f)) : f x * gammaPeak m ≤ C := by
    by_contra! hh
    let F:ℝ→ℝ:=fun t=> f x*gammaPeak m*t^m
    have hF : Continuous F:=by unfold F; fun_prop
    have hF1 : C<F 1 := by simpa [F] using hh
    obtain ⟨δ,hδ,Hδ⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const hF) 1 hF1
    let t:ℝ:=1-min δ 1/2
    have ht:0<t:=by dsimp [t]; linarith [min_le_right δ (1:ℝ)]
    have ht1:t<1:=by dsimp [t]; have h:=lt_min hδ (by norm_num : (0:ℝ)<1); linarith
    have htf : C<F t := by
      apply Hδ
      rw [mem_ball,Real.dist_eq]
      have h : t-1≤0:=by linarith
      rw [abs_of_nonpos h]
      dsimp [t]
      linarith [min_le_left δ (1:ℝ)]
    obtain ⟨l,r,hlr,hxI,hI,hα⟩:=interior_compact_interval_mass hf hn hi h1 hLC hx ht.le ht1
    let α:=∫ y in Icc l r,f y
    have hαpos:0<α:=ht.trans hα
    obtain ⟨d,hd⟩:=compact_interval_mode hf hn hi hLC hlr hI hαpos
    let ν:=densityMeasure d.f
    let _ : IsProbabilityMeasure ν := d.prob
    let k:=ENNReal.ofReal α
    have hk:k≠0:=(ENNReal.ofReal_pos.mpr hαpos).ne'
    have hkt:k≠⊤:=ENNReal.ofReal_ne_top
    have hdom1 : k • ν ≤ μ := by
      change ENNReal.ofReal α • densityMeasure d.f≤densityMeasure f
      rw [hd]
      exact density_truncation_domination hf hn hαpos
    have : IsFiniteMeasure (k • ν) := ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hkt.lt_top IsFiniteMeasure.measure_univ_lt_top⟩
    have H:=convCopies_mono hdom1 m
    rw [convCopies_smul ν k hkt] at H
    have hpow : k^(m+1)≠0:=pow_ne_zero _ hk
    have hpowt : k^(m+1)≠⊤:=ENNReal.pow_ne_top hkt
    have H2 : convCopies ν m ≤ ENNReal.ofReal (C/α^(m+1)) • volume := by
      calc
        convCopies ν m = (k^(m+1))⁻¹ • (k^(m+1) • convCopies ν m) := by
          rw [smul_smul,ENNReal.inv_mul_cancel hpow hpowt,one_smul]
        _ ≤ (k^(m+1))⁻¹ • (ENNReal.ofReal C • volume) := by
          exact smul_le_smul_left _ (H.trans hdom)
        _ = _ := by
          rw [smul_smul,show k^(m+1)=ENNReal.ofReal (α^(m+1)) by
            rw [ENNReal.ofReal_pow hαpos.le]]
          rw [mul_comm,←div_eq_mul_inv,←ENNReal.ofReal_div_of_pos (pow_pos hαpos _)]
    have H3:=sharp d (C/α^(m+1)) (div_nonneg hC (pow_nonneg hαpos.le _)) H2
    have hM : f x/α≤d.M := by
      have Hd:=d.mode x
      have Hx := congrFun hd x
      rw [indicator_of_mem hxI] at Hx
      change d.f x≤d.M at Hd
      rw [Hx] at Hd
      exact Hd
    have hPk:=gammaPeak_pos m
    have H4: (f x/α)*gammaPeak m≤C/α^(m+1) :=
      (mul_le_mul_of_nonneg_right hM hPk.le).trans H3
    have H5:= (mul_le_mul_of_nonneg_right H4 (pow_nonneg hαpos.le (m+1)))
    rw [div_mul_cancel₀ _ (pow_pos hαpos _).ne'] at H5
    have he: (f x/α)*gammaPeak m*α^(m+1)=f x*gammaPeak m*α^m := by
      rw [pow_succ];field_simp [hαpos.ne']
    rw [he] at H5
    have H6:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hα.le m) (mul_nonneg (hn x) hPk.le)
    exact (not_lt_of_ge (H6.trans H5)) htf
  have hC':0≤C/gammaPeak m:=div_nonneg hC (gammaPeak_pos m).le
  have hs : ∀ᵐ x ∂(volume:Measure ℝ), f x≤C/gammaPeak m := by
    have hnull := (posSupport_convex hLC).addHaar_frontier (volume:Measure ℝ)
    have hOff : ∀ᵐ x ∂(volume:Measure ℝ), x∉frontier (posSupport f) := by rw [ae_iff]; simp only [not_not]; exact hnull
    filter_upwards [hOff] with x hx
    by_cases hp:f x>0
    · have hI:x∈interior (posSupport f):=by
        by_contra hi'
        exact hx ⟨subset_closure hp,hi'⟩
      exact (le_div_iff₀ (gammaPeak_pos m)).mpr (hInterior x hI)
    · exact (le_of_not_gt hp).trans hC'
  have hdomF : densityMeasure f≤ENNReal.ofReal (C/gammaPeak m)•volume := by
    rw [←withDensity_const]
    exact withDensity_mono (hs.mono fun _ h=>ENNReal.ofReal_le_ofReal h)
  intro x
  exact (le_div_iff₀ (gammaPeak_pos m)).mp (density_domination_lc hC' hn h1 hLC hdomF x)

end ReverseRogozin
#print axioms ReverseRogozin.lift_iid_no_mode
