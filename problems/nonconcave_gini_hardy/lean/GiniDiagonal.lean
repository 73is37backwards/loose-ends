module
public import problems.nonconcave_gini_hardy.lean.GiniPower
set_option warningAsError true
@[expose] public section

open Set Filter
open scoped Topology BigOperators
namespace GiniHardy

noncomputable def L (u : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, x i ^ (-u) * Real.log (x i)
noncomputable def Gdiag (u : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ := Real.exp (L u x n / S u x n)
noncomputable def Cdiag (u : ℝ) : ℝ := Real.exp (1/(u+1))

theorem S_positive (u : ℝ) (x : ℕ → ℝ) (hx : ∀ i, 0<x i) {n : ℕ} (hn : 0<n) :
    0 < S u x n := by
  unfold S
  apply Finset.sum_pos
  · intro i hi
    exact Real.rpow_pos_of_pos (hx i) _
  · exact ⟨0,Finset.mem_range.mpr hn⟩

theorem S_parameter_deriv (u : ℝ) (x : ℕ→ℝ) (hx : ∀ i, 0<x i) (n : ℕ) :
    HasDerivAt (fun v => S v x n) (-L u x n) u := by
  have hh (i : ℕ) : HasDerivAt (fun v : ℝ => x i ^ (-v))
      (-(x i ^ (-u)*Real.log (x i))) u := by
    have d := ((hasDerivAt_id u).neg.const_mul (Real.log (x i))).exp
    convert d using 1
    · ext v
      rw [Real.rpow_def_of_pos (hx i)]
      rfl
    · rw [Real.rpow_def_of_pos (hx i)]
      simp only [Pi.neg_apply, id_eq, mul_neg, mul_one]
  have he := HasDerivAt.fun_sum (u:=Finset.range n) (fun i _ => hh i)
  simpa only [S,L,Finset.sum_neg_distrib] using he

theorem parameter_G_limit (u : ℝ) (x : ℕ→ℝ) (hx : ∀ i, 0<x i) {n : ℕ} (hn : 0<n) :
    Tendsto (fun v => G u v x n) (𝓝[>] u) (𝓝 (Gdiag u x n)) := by
  have hpos := S_positive u x hx hn
  have hder := ((S_parameter_deriv u x hx n).log hpos.ne').neg
  have hder' : HasDerivAt (fun v => -Real.log (S v x n)) (L u x n / S u x n) u := by
    convert hder using 1
    ring
  have hsl := hder'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)
  have he := Real.continuous_exp.continuousAt.tendsto.comp hsl
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change Real.exp (slope (fun w => -Real.log (S w x n)) u v)=G u v x n
  unfold G ratio
  rw [Real.rpow_def_of_pos (div_pos hpos (S_positive v x hx hn)),
    Real.log_div hpos.ne' (S_positive v x hx hn).ne',slope_def_field]
  congr 1
  ring

theorem parameter_C_limit {u : ℝ} (hu : 0<u) :
    Tendsto (fun v => C u v) (𝓝[>] u) (𝓝 (Cdiag u)) := by
  have hu1 : 0<u+1 := by linarith
  have hd : HasDerivAt (fun v : ℝ => Real.log (v+1)) (1/(u+1)) u := by
    exact ((hasDerivAt_id u).add_const (1:ℝ)).log hu1.ne'
  have hsl := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)
  have he := Real.continuous_exp.continuousAt.tendsto.comp hsl
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hvu : u<v := hv
  have hv1 : 0<v+1 := by linarith
  change Real.exp (slope (fun w : ℝ => Real.log (w+1)) u v)=C u v
  unfold C
  rw [Real.rpow_def_of_pos (div_pos hv1 hu1),Real.log_div hv1.ne' hu1.ne',slope_def_field]
  congr 1
  ring

/-- Continuity of finite sums transfers the exact upper bound to the diagonal. -/
theorem finite_diagonal_of_power {u : ℝ} (hu : 0<u) (x : ℕ→ℝ) (hx : ∀ i, 0<x i)
    (N : ℕ) (hpower : ∀ v : ℝ, u<v →
      ∑ i ∈ Finset.range N, G u v x (i+1) ≤ C u v * ∑ i ∈ Finset.range N, x i) :
    ∑ i ∈ Finset.range N, Gdiag u x (i+1) ≤ Cdiag u * ∑ i ∈ Finset.range N, x i := by
  have hl : Tendsto (fun v => ∑ i ∈ Finset.range N, G u v x (i+1)) (𝓝[>] u)
      (𝓝 (∑ i ∈ Finset.range N, Gdiag u x (i+1))) := by
    apply tendsto_finsetSum
    intro i hi
    exact parameter_G_limit u x hx (Nat.succ_pos i)
  have hr : Tendsto (fun v => C u v * ∑ i ∈ Finset.range N, x i) (𝓝[>] u)
      (𝓝 (Cdiag u * ∑ i ∈ Finset.range N, x i)) := (parameter_C_limit hu).mul tendsto_const_nhds
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact hpower v hv

theorem finite_diagonal_bound {u : ℝ} (hu : 0<u) (x : ℕ→ℝ) (hx : ∀ i, 0<x i)
    (N : ℕ) :
    ∑ i ∈ Finset.range N, Gdiag u x (i+1) ≤ Cdiag u * ∑ i ∈ Finset.range N, x i :=
  finite_diagonal_of_power hu x hx N (fun _ hv => finite_power_bound hu hv x hx N)

end GiniHardy

namespace GiniHardy

/-- Monotonicity toward the diagonal is a direct exponential tangent inequality. -/
theorem power_le_diagonal {u v : ℝ} (huv : u<v) (x : ℕ→ℝ) (hx : ∀ i, 0<x i)
    {n : ℕ} (hn : 0<n) : G u v x n ≤ Gdiag u x n := by
  let μ := L u x n / S u x n
  let d := v-u
  have hd : 0<d := sub_pos.mpr huv
  have hSu := S_positive u x hx hn
  have hSv := S_positive v x hx hn
  have hterm (i : ℕ) :
      x i ^ (-u) * Real.exp (d*(μ-Real.log (x i))) =
        Real.exp (d*μ) * x i ^ (-v) := by
    rw [Real.rpow_def_of_pos (hx i),Real.rpow_def_of_pos (hx i),←Real.exp_add,←Real.exp_add]
    congr 1
    dsimp [d]
    ring
  have hsum : ∑ i ∈ Finset.range n, x i ^ (-u) * (1+d*(μ-Real.log (x i))) =
      S u x n := by
    simp only [mul_add,mul_one,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ Finset.range n, x i ^ (-u) * (d*μ) = d*μ*S u x n := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have h2 : ∑ i ∈ Finset.range n, x i ^ (-u) * (d*Real.log (x i)) = d*L u x n := by
      unfold L
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h1,h2]
    have hm : μ*S u x n = L u x n := div_mul_cancel₀ _ hSu.ne'
    change S u x n + (d*μ*S u x n-d*L u x n)=S u x n
    rw [mul_assoc,hm,sub_self,add_zero]
  have hAB : S u x n ≤ Real.exp (d*μ)*S v x n := by
    rw [← hsum]
    calc
      _ ≤ ∑ i ∈ Finset.range n, x i ^ (-u) * Real.exp (d*(μ-Real.log (x i))) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hx i).le _)
        linarith [Real.add_one_le_exp (d*(μ-Real.log (x i)))]
      _ = _ := by simp_rw [hterm]; rw [S,Finset.mul_sum]
  have hratio : S u x n / S v x n ≤ Real.exp (d*μ) :=
    (div_le_iff₀ hSv).mpr hAB
  change (S u x n / S v x n)^(1/d) ≤ Real.exp μ
  calc
    _ ≤ (Real.exp (d*μ))^(1/d) :=
      Real.rpow_le_rpow (div_nonneg hSu.le hSv.le) hratio (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      field_simp

/-- Any finite bound for the diagonal must dominate all neighboring sharp constants. -/
theorem diagonal_sharp_of_power {u : ℝ} (hu : 0<u)
    (hsharp : ∀ v : ℝ, u<v → ∀ M : ℝ,
      (∀ (x : ℕ→ℝ), (∀ i, 0<x i) → ∀ N : ℕ,
        ∑ i ∈ Finset.range N, G u v x (i+1) ≤ M * ∑ i ∈ Finset.range N, x i) →
        C u v ≤ M)
    {M : ℝ}
    (hM : ∀ (x : ℕ→ℝ), (∀ i, 0<x i) → ∀ N : ℕ,
      ∑ i ∈ Finset.range N, Gdiag u x (i+1) ≤ M * ∑ i ∈ Finset.range N, x i) :
    Cdiag u ≤ M := by
  have H (v : ℝ) (hv : u<v) : C u v ≤ M := by
    apply hsharp v hv M
    intro x hx N
    exact (Finset.sum_le_sum fun i _ => power_le_diagonal hv x hx (Nat.succ_pos i)).trans (hM x hx N)
  apply le_of_tendsto_of_tendsto (parameter_C_limit hu) (tendsto_const_nhds (x:=M))
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact H v hv

end GiniHardy
