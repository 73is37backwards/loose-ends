module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeEnergy
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioSigns

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory
namespace Occupancy
noncomputable section
open ErdosHall

theorem selectedLog_eq_mass (P:Finset ℕ) (ω:PrimeBits P) :
    selectedLog ω=selectedLogMass P ω := by
  rw [selectedLog,selectedIndices,sum_filter,selectedLogMass]

/-- Uniform good-past constants, before specifying the cutoff prime set.
The remaining three numerical hypotheses are the reciprocal Mertens grid
estimate, the oscillatory reciprocal estimate, and first Mertens. -/
theorem good_past_parameters (H T M C Mlog ε : ℝ)
    (hH:0<H) (hT:0<T) (hM:0≤M) (hε:0<ε) :
    ∃ b:ℝ,0<b ∧ ∃ w:ℕ,2≤w ∧ ∃ t₀:ℝ,0<t₀ ∧
      ∀ (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val) (t:ℝ), t₀≤t →
      (∀j∈gridIndices t H (Classical.choice (energy_parameters_exist M (ε/2) hM (by linarith))).J,
        |meanAbove (primeQ P) (primeEll P) (gridCut t j)-(j:ℝ)|≤M) →
      (∀θ,0<θ→θ≤T→max H θ⁻¹≤t→
        cosineSum (primeQ P) (primeEll P) (max H θ⁻¹) θ≤C ∧
        cosineSum (primeQ P) (primeEll P) (max H θ⁻¹) (2*θ)≤C) →
      (∑ i:P,Real.log i.val/(i.val:ℝ)≤Mlog*t) →
      (∀ω:PrimeBits P, (1/8:ℝ)≤ratioLength P ω T⁻¹*halfEnergy primeB (primeEll P) ω T) →
      1-ε≤eventProb (Finset.univ.filter (fun ω:PrimeBits P=>
        b*t≤ratioLength P ω T⁻¹ ∧ selectedLogMass P ω≤(w:ℝ)*t)) := by
  classical
  let p := Classical.choice (energy_parameters_exist M (ε/2) hM (by linarith))
  let D := energyConstant p H T C
  have hD : 0<D := by
    unfold D energyConstant
    have H₁ : 0<energyCut p := Real.exp_pos _
    have H₂ : 0≤energyK p H T C/(p.α*Real.log 3-1) := by
      exact div_nonneg (Real.exp_nonneg _) (by linarith [p.hβ])
    exact div_pos (by linarith) (by linarith)
  let b := (1/8:ℝ)/D
  have hb : 0<b := div_pos (by norm_num) hD
  obtain ⟨w,hw⟩ := exists_nat_ge (max 2 (4*Mlog/ε))
  have hw2 : 2≤w := by exact_mod_cast ((le_max_left _ _).trans hw)
  have hw0 : 0<(w:ℝ) := by exact_mod_cast (by omega : 0<w)
  have hwM : 2*Mlog≤(ε/2)*(w:ℝ) := by
    have H := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hw)
    nlinarith
  let t₀ := max 1 (max (H*energyCut p) (energyCut p/T))
  have ht₀ : 0<t₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b,hb,w,hw2,t₀,ht₀,?_⟩
  intro P hp t ht hmean hcos hlog hkernel
  have htpos : 0<t := ht₀.trans_le ht
  have hp0 : ∀ i : P, 0 < i.val := fun i=>by have := hp i;omega
  let : ∀i:P,Nonempty (Fin i.val) := fun i=>⟨⟨0,hp0 i⟩⟩
  have hlargeH : H*energyCut p≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hlargeT : energyCut p/t≤T := by
    apply (div_le_iff₀ htpos).mpr
    have H := (div_le_iff₀ hT).mp ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
    simpa [mul_comm] using H
  have hq0 : ∀i:P,0≤primeQ P i := by intro i;unfold primeQ;positivity
  have hq1 : ∀i:P,primeQ P i≤1 := by
    intro i
    unfold primeQ
    have hi := hp i
    exact (div_le_one (by exact_mod_cast hp0 i)).mpr (by exact_mod_cast (by omega : 1 ≤ i.val))
  have hprod := prime_productLaw P hp0
  have hChernoff := chernoff_of_product primeB (primeQ P) (primeEll P) hprod hq0 hq1
  have henergy := uniform_energy_bad primeB (primeQ P) (primeEll P)
    hprod hq0 hq1 hChernoff H T M C (ε/2) t hH hT hM (by linarith) htpos p
    hlargeH hlargeT hmean hcos
  have hlog' := log_bad_probability P hp0 t Mlog (ε/2) w htpos (by linarith) hw0 hwM hlog
  have hkernel' : ∀ω:PrimeBits P,b*D≤ratioLength P ω T⁻¹*halfEnergy primeB (primeEll P) ω T := by
    intro ω
    have he : b*D=(1/8:ℝ) := by dsimp [b]; field_simp
    rw [he]
    exact hkernel ω
  have h := good_past_from_energy P hp0 (fun ω=>ratioLength P ω T⁻¹)
    T t b D w ε htpos hD hb hε
    (fun ω=>measureReal_nonneg) hkernel' henergy (hlog'.trans (by linarith))
  simpa only [selectedLog_eq_mass] using h

#print axioms good_past_parameters

end
end Occupancy

