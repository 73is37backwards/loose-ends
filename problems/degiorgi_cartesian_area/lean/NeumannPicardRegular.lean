module

public import problems.degiorgi_cartesian_area.lean.NeumannPicardContraction

@[expose] public section

namespace DeGiorgiCartesian

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

/-- Bounded Picard iterates and direct contraction to a given weak solution
produce its actual W²,p representative, without assuming nonlinear
regularity. Strictly positive `R` and connectedness of the Euclidean ball
enter only through the classical linear and Sobolev hypotheses. -/
theorem neumann_picard_regular {n k : ℕ} {p : ℝ≥0∞} {C : ℝ}
    (I : NeumannInputs n k p C) (hC : 0 ≤ C)
    (c : DomainPoint n) (R : ℝ) (hR : 0 < R)
    (u : SobolevField n k) (hu : W1 c R 2 u)
    (h : DomainPoint n → TargetPoint k) (hh : MemLp h p (ballMeasure c R))
    (hmean : (∫ x, h x ∂ballMeasure c R) = 0)
    (B : AreaMat n k → AreaMat n k) (η : ℝ≥0) (hBc : ContDiff ℝ 1 B)
    (hBl : LipschitzWith η B) (hη : (η:ℝ) < 1)
    (hCe : C * ((n:ℝ)*η) ≤ 1/2)
    (hBn : ∀ A ν, matVec A ν = 0 → matVec (B A) ν = 0)
    (hWeak : GreenIdentity c R (u.grad + B ∘ u.grad) h) :
    ∃ (v : SobolevField n k) (H : DomainPoint n → HessMat n k),
      NeumannState c R p v H ∧ v.value =ᵐ[ballMeasure c R] u.value ∧
      v.grad =ᵐ[ballMeasure c R] u.grad ∧
      normP c R p H ≤ 2*C*normP c R p h := by
  let State := {z : SobolevField n k × (DomainPoint n → HessMat n k) //
    NeumannState c R p z.1 z.2 ∧ (∫ x, z.1.value x ∂ballMeasure c R) = 0}
  have hz : MemLp (0 : DomainPoint n → TargetPoint k) p (ballMeasure c R) := MemLp.zero
  obtain ⟨v0,H0,hv0,hm0,_,hb0⟩ :=
    I.poisson c R hR (0 : DomainPoint n → TargetPoint k) hz (integral_zero _ _)
  let z0 : State := ⟨(v0,H0),hv0,hm0⟩
  have hn0 : normP c R p H0 ≤ 0 := by
    simpa [normP] using hb0
  have hNext (z : State) : ∃ z' : State,
      GreenIdentity c R (z'.1.1.grad + B ∘ z.1.1.grad) h ∧
      normP c R p z'.1.2 ≤ C * (normP c R p h + ((n:ℝ)*η)*normP c R p z.1.2) := by
    obtain ⟨v',H',hv',hm',hg',hb'⟩ :=
      neumann_picard_step I hC c R hR h hh hmean B η hBc hBl hBn z.1.1 z.1.2 z.2.1
    exact ⟨⟨(v',H'),hv',hm'⟩,hg',hb'⟩
  choose next hnext using hNext
  let seq : ℕ → State := Nat.rec z0 (fun _ z => next z)
  let v : ℕ → SobolevField n k := fun j => (seq j).1.1
  let H : ℕ → DomainPoint n → HessMat n k := fun j => (seq j).1.2
  have hstate : ∀ j, NeumannState c R p (v j) (H j) := fun j => (seq j).2.1
  have hstateMean : ∀ j, (∫ x, (v j).value x ∂ballMeasure c R) = 0 :=
    fun j => (seq j).2.2
  have hstep : ∀ j, GreenIdentity c R ((v (j+1)).grad + B ∘ (v j).grad) h :=
    fun j => (hnext (seq j)).1
  have hboundStep : ∀ j, normP c R p (H (j+1)) ≤
      C * (normP c R p h + ((n:ℝ)*η)*normP c R p (H j)) :=
    fun j => (hnext (seq j)).2
  let K := 2*C*normP c R p h
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (lpNorm_nonneg _ _ _)
  have he : 0 ≤ (n:ℝ)*η := mul_nonneg (Nat.cast_nonneg _) η.coe_nonneg
  have hbound : ∀ j, normP c R p (H j) ≤ K := by
    intro j
    induction j with
    | zero => exact hn0.trans hK
    | succ j ih =>
      calc
        normP c R p (H (j+1)) ≤
            C * (normP c R p h + ((n:ℝ)*η)*normP c R p (H j)) := hboundStep j
        _ ≤ C * (normP c R p h + ((n:ℝ)*η)*K) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih he)) hC
        _ = C * normP c R p h + (C * ((n:ℝ)*η))*K := by ring
        _ ≤ C * normP c R p h + (1/2)*K :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hCe hK)
        _ = K := by dsimp [K]; ring
  let D := fun j => normP c R 2 ((v j).grad-u.grad)
  have hD_nonneg : ∀ j, 0 ≤ D j := fun j => lpNorm_nonneg _ _ _
  have hDstep : ∀ j, D (j+1) ≤ (η:ℝ)*D j := fun j =>
    neumann_picard_contraction c R u (v j) (v (j+1)) hu
      (hstate j).2.1 (hstate (j+1)).2.1 B η hBc.continuous hBl h
      (hh.mono_exponent I.exponent) hWeak (hstep j)
  have hDbound : ∀ j, D j ≤ (η:ℝ)^j * D 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        D (j+1) ≤ (η:ℝ)*D j := hDstep j
        _ ≤ (η:ℝ)*((η:ℝ)^j*D 0) := mul_le_mul_of_nonneg_left ih η.coe_nonneg
        _ = _ := by rw [pow_succ]; ring
  have hDlim : Tendsto D atTop (𝓝 0) :=
    squeeze_zero hD_nonneg hDbound (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one η.coe_nonneg hη).mul_const (D 0))
  obtain ⟨v',H',s,hs,hv',hb',hL⟩ :=
    I.compact c R hR v H K hstate hstateMean hbound
  have hDiff : ∀ j, normP c R 2 (v'.grad-u.grad) ≤
      normP c R 2 ((v (s j)).grad-v'.grad) + D (s j) := by
    intro j
    let hvg := (hstate (s j)).2.1.2.1
    let hv'g := hv'.2.1.2.1
    let hug := hu.2.1
    change lpNorm (ballMeasure c R) 2 (v'.grad-u.grad) ≤
        lpNorm (ballMeasure c R) 2 ((v (s j)).grad-v'.grad) +
          lpNorm (ballMeasure c R) 2 ((v (s j)).grad-u.grad)
    unfold lpNorm
    rw [← Lp.norm_toLp _ (hv'g.sub hug), hv'g.toLp_sub hug,
      ← Lp.norm_toLp _ (hvg.sub hv'g), hvg.toLp_sub hv'g,
      ← Lp.norm_toLp _ (hvg.sub hug), hvg.toLp_sub hug]
    rw [norm_sub_rev (hvg.toLp _) (hv'g.toLp _)]
    calc
      ‖hv'g.toLp _ - hug.toLp _‖ =
          ‖(hv'g.toLp _ - hvg.toLp _) + (hvg.toLp _ - hug.toLp _)‖ := by
        congr 1
        abel
      _ ≤ _ := norm_add_le _ _
  have hDlim' : Tendsto (D ∘ s) atTop (𝓝 0) := hDlim.comp hs.tendsto_atTop
  have hSumLim : Tendsto (fun j => normP c R 2 ((v (s j)).grad-v'.grad) + D (s j))
      atTop (𝓝 0) := by simpa using hL.add hDlim'
  have hzero : normP c R 2 (v'.grad-u.grad) = 0 := by
    apply le_antisymm _ (lpNorm_nonneg _ _ _)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hSumLim (Eventually.of_forall hDiff)
  have heq : v'.grad =ᵐ[ballMeasure c R] u.grad := by
    have hg' := hv'.2.1.2.1
    have hg := hu.2.1
    apply (MemLp.toLp_eq_toLp_iff hg' hg).mp
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hg'.toLp_sub hg, Lp.norm_toLp]
    exact hzero
  obtain ⟨a,ha⟩ := I.constant_difference c R hR u v' hu hv'.2.1 heq.symm
  exact ⟨⟨fun x => v'.value x+a, v'.grad⟩,H',
    I.shift_constant c R hR v' H' a hv',ha,heq,hb'⟩

end DeGiorgiCartesian
