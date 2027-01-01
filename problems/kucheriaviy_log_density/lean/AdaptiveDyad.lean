module
public import problems.kucheriaviy_log_density.lean.SupercriticalFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Filter
open scoped Topology

/-- An integer adaptive scale requiring neither real exponent rounding nor
a regularity assumption on the moving parameter. -/
def adaptiveT (L : ℕ) (a : ℝ) : ℕ := Nat.sqrt (Nat.sqrt (min L ⌊a⌋₊))

theorem adaptive_four_le_min (L : ℕ) (a : ℝ) :
    (adaptiveT L a)^4 ≤ min L ⌊a⌋₊ := by
  let m := min L ⌊a⌋₊
  change (Nat.sqrt (Nat.sqrt m))^4 ≤ m
  have h1 := Nat.sqrt_le' (Nat.sqrt m)
  have h2 := Nat.sqrt_le' m
  calc
    _ = ((Nat.sqrt (Nat.sqrt m))^2)^2 := by ring
    _ ≤ (Nat.sqrt m)^2 := Nat.pow_le_pow_left h1 _
    _ ≤ m := h2

theorem adaptive_four_le_L (L : ℕ) (a : ℝ) : (adaptiveT L a)^4 ≤ L :=
  (adaptive_four_le_min L a).trans (min_le_left _ _)

theorem adaptive_four_le_a (L : ℕ) {a : ℝ} (ha : 0≤a) : (adaptiveT L a:ℝ)^4 ≤ a := by
  have hh : (adaptiveT L a)^4 ≤ ⌊a⌋₊ := (adaptive_four_le_min L a).trans (min_le_right _ _)
  exact (show (adaptiveT L a:ℝ)^4 ≤ (⌊a⌋₊:ℝ) by exact_mod_cast hh).trans (Nat.floor_le ha)

theorem adaptiveT_tendsto {ι : Type*} {l : Filter ι} {L : ι→ℕ} {a : ι→ℝ}
    (hL : Tendsto L l atTop) (ha : Tendsto a l atTop) :
    Tendsto (fun i => adaptiveT (L i) (a i)) l atTop := by
  apply tendsto_atTop.2
  intro k
  have hf := tendsto_nat_floor_atTop.comp ha
  filter_upwards [(tendsto_atTop.1 hL) (k^4), (tendsto_atTop.1 hf) (k^4)] with i hi1 hi2
  have hm : k^4 ≤ min (L i) ⌊a i⌋₊ := le_min hi1 hi2
  unfold adaptiveT
  apply Nat.le_sqrt'.2
  apply Nat.le_sqrt'.2
  rw [← pow_mul]
  norm_num
  exact ⟨hi1,hi2⟩

theorem dyad_tendsto_atTop {ι : Type*} {l : Filter ι} {N : ι→ℕ}
    (hN : Tendsto N l atTop) : Tendsto (fun i => dyad (N i)) l atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [(tendsto_atTop.1 hN) (2^k)] with i hi
  exact Nat.le_log_of_pow_le (by decide) hi

/-- The selected dyadic truncation j=L/t is large enough that j*a/L diverges,
while t⁴≤L allows the rough-mass estimate at a much smaller prime cutoff. -/
theorem adaptive_ratio_tendsto {ι : Type*} {l : Filter ι} {L : ι→ℕ} {a : ι→ℝ}
    (hL : Tendsto L l atTop) (ha : Tendsto a l atTop) :
    Tendsto (fun i => ((L i/adaptiveT (L i) (a i):ℕ):ℝ)*a i/(L i:ℝ)) l atTop := by
  let t (i : ι) := adaptiveT (L i) (a i)
  have ht := adaptiveT_tendsto hL ha
  have hreal : Tendsto (fun i => (t i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have hlow : Tendsto (fun i => (t i:ℝ)/2) l atTop :=
    hreal.atTop_div_const (by norm_num)
  apply tendsto_atTop_mono' l _ hlow
  filter_upwards [(tendsto_atTop.1 ht) 2, (tendsto_atTop.1 ha) 0] with i hi ha0
  let j := L i / t i
  have hti : 2≤t i := hi
  have ht4 : (t i)^4 ≤ L i := adaptive_four_le_L _ _
  have ha4 : (t i:ℝ)^4 ≤ a i := adaptive_four_le_a _ ha0
  have htL : t i≤L i := by
    calc
      _ = (t i)^1 := by simp
      _ ≤ (t i)^4 := pow_le_pow_right₀ (by omega : 1≤t i) (by decide)
      _ ≤ _ := ht4
  have hj : 1≤j := (Nat.le_div_iff_mul_le (by omega : 0<t i)).mpr (by simpa using htL)
  have hrem := Nat.mod_lt (L i) (by omega : 0<t i)
  have hdecomp := Nat.mod_add_div (L i) (t i)
  have hjt : t i ≤ t i*(L i/t i) := by
    simpa using Nat.mul_le_mul_left (t i) hj
  have hLt : L i ≤ 2*(L i/t i)*t i := by
    calc
      _ ≤ t i*(L i/t i)+t i := by omega
      _ ≤ t i*(L i/t i)+t i*(L i/t i) := Nat.add_le_add_left hjt _
      _ = _ := by ring
  have hLpos : 0<(L i:ℝ) := by exact_mod_cast (show 0<L i by omega)
  have hcast : (L i:ℝ) ≤ 2*(j:ℝ)*(t i:ℝ) := by exact_mod_cast hLt
  have hpow : (t i:ℝ)≤(t i:ℝ)^3 := by
    conv_lhs => rw [←pow_one (t i:ℝ)]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤t i by omega)) (by decide)
  change (t i:ℝ)/2 ≤ (j:ℝ)*a i/(L i:ℝ)
  apply (le_div_iff₀ hLpos).2
  calc
    _ ≤ (t i:ℝ)^3/2*(L i:ℝ) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow (by norm_num)) hLpos.le
    _ ≤ (t i:ℝ)^3/2*(2*(j:ℝ)*(t i:ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = (j:ℝ)*(t i:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha4 (by positivity)

theorem adaptive_supercritical_power {ι : Type*} {l : Filter ι} {L : ι→ℕ} {r : ι→ℝ}
    (hL : Tendsto L l atTop) (hr : ∀ᶠ i in l, 1<r i)
    (ha : Tendsto (fun i => (L i:ℝ)*Real.log (r i)) l atTop) :
    Tendsto (fun i => (r i)^(L i/adaptiveT (L i) ((L i:ℝ)*Real.log (r i)))) l atTop := by
  have hh := adaptive_ratio_tendsto hL ha
  have hlog : Tendsto (fun i => ((L i/adaptiveT (L i) ((L i:ℝ)*Real.log (r i)):ℕ):ℝ) *
      Real.log (r i)) l atTop := by
    apply hh.congr'
    filter_upwards [(tendsto_atTop.1 hL) 1] with i hi
    have hne : (L i:ℝ)≠0 := by exact_mod_cast (show L i≠0 by omega)
    field_simp
  have he := Real.tendsto_exp_atTop.comp hlog
  apply he.congr'
  filter_upwards [hr] with i hi
  simp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0<r i)]

theorem adaptive_subcritical_tail {ι : Type*} {l : Filter ι} {L : ι→ℕ} {r : ι→ℝ}
    (hL : Tendsto L l atTop) (hr : ∀ᶠ i in l, 0<r i ∧ r i<1)
    (ha : Tendsto (fun i => (L i:ℝ)*(1-r i)) l atTop) :
    Tendsto (fun i => (r i)^(L i/adaptiveT (L i) ((L i:ℝ)*(1-r i)))) l (𝓝 0) := by
  have hh := adaptive_ratio_tendsto hL ha
  have hlam : Tendsto (fun i => ((L i/adaptiveT (L i) ((L i:ℝ)*(1-r i)):ℕ):ℝ) *
      (1-r i)) l atTop := by
    apply hh.congr'
    filter_upwards [(tendsto_atTop.1 hL) 1] with i hi
    have hne : (L i:ℝ)≠0 := by exact_mod_cast (show L i≠0 by omega)
    field_simp
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlam)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [hr] with i hi
    exact pow_nonneg hi.1.le _
  · filter_upwards [hr] with i hi
    let j := L i/adaptiveT (L i) ((L i:ℝ)*(1-r i))
    change (r i)^j ≤ Real.exp (-((j:ℝ)*(1-r i)))
    rw [← Real.exp_log hi.1, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_le_sub_one_of_pos hi.1
    have hm := mul_le_mul_of_nonneg_left hlog (show 0≤(j:ℝ) by positivity)
    rw [Real.exp_log hi.1]; linarith

end
end Kucheriaviy
