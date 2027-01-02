module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Golden
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace ERSGolden

open Filter
open scoped Topology

/-- The finite ordered-pair estimate used in the asymptotic argument. -/
def finiteEstimate (d : ℕ) (n k E : ℕ → ℕ) : Prop :=
  ∀ j T : ℕ, 1 ≤ T →
    (n j:ℝ)^2 ≤ (n j:ℝ) + (E j:ℝ) *
      (4*(n j:ℝ)/(T:ℝ) + 2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k j:ℝ)^(d-2) +
        2*goldenR^5*(k j:ℝ)^(d-1))

/-- A positive asymptotic degree scale converts into the corresponding
power ratio, without any restriction on the sequence of edge counts. -/
theorem scale_power_ratio {d : ℕ} (hd : 3 ≤ d) {c : ℝ}
    (n k : ℕ → ℕ)
    (hscale : Tendsto (fun j => (k j:ℝ)/(n j:ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c)) :
    Tendsto (fun j => (k j:ℝ)^(d-1)/(n j:ℝ)) atTop (𝓝 (c^(d-1))) := by
  have hp : (0:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have he : (1/((d-1:ℕ):ℝ))*((d-1:ℕ):ℝ) = 1 := div_mul_cancel₀ _ hp.ne'
  convert hscale.pow (d-1) using 1
  ext j
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), he, Real.rpow_one]

/-- The degree parameter diverges for a positive scale and growing order. -/
theorem scale_degree_atTop {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c)
    (n k : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hscale : Tendsto (fun j => (k j:ℝ)/(n j:ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c)) :
    Tendsto (fun j => (k j:ℝ)) atTop atTop := by
  have hp : (0:ℝ) < ((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  have hnR : Tendsto (fun j => (n j:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hroot : Tendsto (fun j => (n j:ℝ)^(1/((d-1:ℕ):ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hp)).comp hnR
  refine (Filter.Tendsto.pos_mul_atTop hc hscale hroot).congr' ?_
  filter_upwards [hnR.eventually (eventually_gt_atTop (0:ℝ))] with j hj
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hj _).ne'

/-- Fixed-threshold normalization and limit. The limit in the integer
threshold is taken only after the graph-order limit, so no sparse-edge
assumption or uniform approximation in the threshold is necessary. -/
theorem asymptotic_golden_bound {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c)
    (n k E : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hscale : Tendsto (fun j => (k j:ℝ)/(n j:ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c))
    (hfinite : finiteEstimate d n k E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      goldenConstant-ε ≤ (E j:ℝ)*(k j:ℝ)^(d-1)/(n j:ℝ)^2 := by
  intro ε hε
  have hnR : Tendsto (fun j => (n j:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hkR := scale_degree_atTop hd hc n k hn hscale
  have hpow := scale_power_ratio hd n k hscale
  have hratioInv : Tendsto (fun j => (n j:ℝ)/(k j:ℝ)^(d-1)) atTop
      (𝓝 ((c^(d-1))⁻¹)) := by
    simpa only [inv_div] using hpow.inv₀ (pow_ne_zero _ hc.ne')
  have hcp : 0 < c^(d-1) := pow_pos hc _
  have hrp : 0 < 2*goldenR^5 := by positivity [goldenR_pos]
  -- Take the threshold limit first when choosing a fixed admissible T.
  have hfT : Tendsto (fun T : ℕ => 4*(c^(d-1))⁻¹/(T:ℝ)+2*goldenR^5)
      atTop (𝓝 (2*goldenR^5)) := by
    simpa only [zero_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (4*(c^(d-1))⁻¹)).add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2*goldenR^5) atTop (𝓝 (2*goldenR^5)))
  have hTf : Tendsto (fun T : ℕ => 1/(4*(c^(d-1))⁻¹/(T:ℝ)+2*goldenR^5))
      atTop (𝓝 goldenConstant) := by
    rw [goldenConstant_eq_inv]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).div hfT hrp.ne'
  obtain ⟨T,hT,hTgap⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hTf.eventually (eventually_gt_nhds (sub_lt_self _ hε)))).exists
  have hTR : (0:ℝ) < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  let aT : ℝ := 4*(c^(d-1))⁻¹/(T:ℝ)+2*goldenR^5
  let den : ℕ → ℝ := fun j =>
    4*((n j:ℝ)/(k j:ℝ)^(d-1))/(T:ℝ) +
      2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k j:ℝ)⁻¹ + 2*goldenR^5
  have haT : 0 < aT := by dsimp [aT]; positivity [hcp, goldenR_pos]
  have hden : Tendsto den atTop (𝓝 aT) := by
    dsimp [den,aT]
    have hfirst := (hratioInv.const_mul (4:ℝ)).div_const (T:ℝ)
    have hsecond := hkR.inv_tendsto_atTop.const_mul (2*((d-1:ℕ):ℝ)*(1+(T:ℝ)))
    simpa only [mul_zero,add_zero,Pi.inv_apply] using (hfirst.add hsecond).add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => 2*goldenR^5) atTop (𝓝 (2*goldenR^5)))
  have hnum : Tendsto (fun j => 1-(n j:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero,Pi.inv_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hnR.inv_tendsto_atTop
  have hquot := hnum.div hden haT.ne'
  have hgap : goldenConstant-ε < 1/aT := hTgap
  filter_upwards [hquot.eventually (eventually_gt_nhds hgap),
    hnR.eventually (eventually_gt_atTop (0:ℝ)),
    hkR.eventually (eventually_gt_atTop (0:ℝ))] with j hq hnpos hkpos
  have hdn : 0 < den j := by dsimp [den]; positivity [goldenR_pos]
  have hkp : 0 < (k j:ℝ)^(d-1) := pow_pos hkpos _
  have hn2 : 0 < (n j:ℝ)^2 := pow_pos hnpos _
  have hpowEq : (k j:ℝ)^(d-1) = (k j:ℝ)^(d-2)*(k j:ℝ) := by
    rw [show d-1=d-2+1 by omega,pow_succ]
  have hkdiv : (k j:ℝ)^(d-1)*(k j:ℝ)⁻¹ = (k j:ℝ)^(d-2) := by
    rw [hpowEq, mul_assoc, mul_inv_cancel₀ hkpos.ne', mul_one]
  have hterm₁ : (k j:ℝ)^(d-1) * (4*((n j:ℝ)/(k j:ℝ)^(d-1))/(T:ℝ)) =
      4*(n j:ℝ)/(T:ℝ) := by
    calc
      _ = 4*(((n j:ℝ)/(k j:ℝ)^(d-1))*(k j:ℝ)^(d-1))/(T:ℝ) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hkp.ne']
  have hterm₂ : (k j:ℝ)^(d-1) * (2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k j:ℝ)⁻¹) =
      2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k j:ℝ)^(d-2) := by
    calc
      _ = 2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*((k j:ℝ)^(d-1)*(k j:ℝ)⁻¹) := by ring
      _ = _ := by rw [hkdiv]
  have hcoeff : (k j:ℝ)^(d-1)*den j =
      4*(n j:ℝ)/(T:ℝ) + 2*((d-1:ℕ):ℝ)*(1+(T:ℝ))*(k j:ℝ)^(d-2) +
        2*goldenR^5*(k j:ℝ)^(d-1) := by
    dsimp [den]
    rw [mul_add,mul_add,hterm₁,hterm₂]
    ring
  have hN2 : (1-(n j:ℝ)⁻¹)*(n j:ℝ)^2 = (n j:ℝ)^2-(n j:ℝ) := by
    calc
      _ = (n j:ℝ)^2-((n j:ℝ)⁻¹*(n j:ℝ))*(n j:ℝ) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hnpos.ne',one_mul]
  have hscaleE : (((E j:ℝ)*(k j:ℝ)^(d-1)/(n j:ℝ)^2)*den j)*(n j:ℝ)^2 =
      (E j:ℝ)*((k j:ℝ)^(d-1)*den j) := by
    calc
      _ = (((E j:ℝ)*(k j:ℝ)^(d-1)/(n j:ℝ)^2)*(n j:ℝ)^2)*den j := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn2.ne']; ring
  have hnorm : 1-(n j:ℝ)⁻¹ ≤ ((E j:ℝ)*(k j:ℝ)^(d-1)/(n j:ℝ)^2)*den j := by
    apply (mul_le_mul_iff_left₀ hn2).1
    rw [hN2,hscaleE,hcoeff]
    linarith [hfinite j T hT]
  exact hq.le.trans ((div_le_iff₀ hdn).2 hnorm)

/-- In particular, the normalized edge count cannot have the source's
conjectured limit one at any fixed positive degree scale. -/
theorem no_asymptotic_one {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c)
    (n k E : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hscale : Tendsto (fun j => (k j:ℝ)/(n j:ℝ)^(1/((d-1:ℕ):ℝ))) atTop (𝓝 c))
    (hfinite : finiteEstimate d n k E) :
    ¬ Tendsto (fun j => (E j:ℝ)*(k j:ℝ)^(d-1)/(n j:ℝ)^2) atTop (𝓝 1) := by
  intro hlim
  let ε := (goldenConstant-1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [goldenConstant_gt_one]
  have hgap : (1:ℝ)<goldenConstant-ε := by dsimp [ε]; linarith [goldenConstant_gt_one]
  have hlow := asymptotic_golden_bound hd hc n k E hn hscale hfinite ε hε
  have hupper := hlim.eventually (eventually_lt_nhds hgap)
  obtain ⟨j,hj,hj'⟩ := (hlow.and hupper).exists
  exact (not_lt_of_ge hj) hj'

end ERSGolden
