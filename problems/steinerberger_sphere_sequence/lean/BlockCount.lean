module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import problems.steinerberger_sphere_sequence.lean.Support.Height3Law

@[expose] public section


noncomputable section
namespace SphereSequence.BlockCount
open Set MeasureTheory Metric Finset
open scoped ENNReal BigOperators

variable {β ι : Type*} [MetricSpace β] [MeasurableSpace β] [Fintype ι]

theorem cap_count (μ : Measure β) [IsFiniteMeasure μ]
    (center : ι → β) (cell : ι → Set β) {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    (hmeas : ∀ i, MeasurableSet (cell i))
    (hdisj : Pairwise (fun i j ↦ AEDisjoint μ (cell i) (cell j)))
    (hmass : ∀ i, μ.real (cell i) = h^2/6)
    (hcontain : ∀ i, cell i ⊆ closedBall (center i) (D*h))
    (hcap : ∀ i r, 0 ≤ r → μ.real (closedBall (center i) r) ≤ r^2/4)
    (i : ι) (R : ℝ) (hR : 0 ≤ R) :
    ((univ.filter (fun j ↦ dist (center i) (center j) ≤ R)).card : ℝ)
      ≤ 2*(R/h+D)^2 := by
  classical
  let S : Finset ι := univ.filter (fun j ↦ dist (center i) (center j) ≤ R)
  have hU : (⋃ j ∈ S, cell j) ⊆ closedBall (center i) (R+D*h) := by
    intro x hx
    obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp hx
    have H := hcontain j hxj
    rw [mem_closedBall] at H ⊢
    have hj' : dist (center i) (center j) ≤ R := (Finset.mem_filter.mp hj).2
    have ht := dist_triangle x (center j) (center i)
    rw [dist_comm (center j) (center i)] at ht
    linarith
  have H := measureReal_mono (μ := μ) hU
  have H' := hcap i (R+D*h) (by positivity)
  have hsum : μ.real (⋃ j ∈ S, cell j) = (S.card:ℝ)*(h^2/6) := by
    rw [measureReal_biUnion_finset₀ (fun _ _ _ _ hij ↦ hdisj hij) (fun j _ ↦ (hmeas j).nullMeasurableSet)]
    simp [hmass]
  rw [hsum] at H
  change (S.card:ℝ) ≤ 2*(R/h+D)^2
  have hsq : 0 < h^2 := by positivity
  apply (mul_le_mul_iff_right₀ hsq).mp
  have heq : h^2*(2*(R/h+D)^2) = 2*(R+D*h)^2 := by field_simp
  rw [heq]
  nlinarith only [H.trans H', sq_nonneg (R+D*h)]

omit [MeasurableSpace β] in
/-- Finite dyadic sums.  This lemma does not require bounded diameters a priori:
every finite family fits in a sufficiently large cap. -/
theorem dyadic_rows
    (center : ι → β) (E : ι → ι → ℝ) (h R0 A B q : ℝ)
    (hh : 0 < h) (hR0 : 0 < R0) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hnear : ∀ i, ∑ j ∈ univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h),
      |E i j| ≤ A)
    (hfar : ∀ i m, ∑ j ∈ univ.filter
      (fun j ↦ R0*h*(2:ℝ)^m < dist (center i) (center j) ∧
        dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1)), |E i j| ≤ B*q^m)
    (i : ι) :
    ∑ j, |E i j| ≤ A+B/(1-q) := by
  classical
  have hmono : ∀ m : ℕ, R0*h*(2:ℝ)^m ≤ R0*h*(2:ℝ)^(m+1) := by
    intro m
    rw [pow_succ]
    have hn : 0 ≤ R0*h*(2:ℝ)^m := by positivity
    linarith
  have hf : ∀ m : ℕ,
      (∑ j ∈ univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^m),
        |E i j|) ≤ A+B*(∑ k ∈ range m, q^k) := by
    intro m
    induction m with
    | zero => simpa using hnear i
    | succ m ih =>
      let S : Finset ι := univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^m)
      let T : Finset ι := univ.filter (fun j ↦ R0*h*(2:ℝ)^m < dist (center i) (center j) ∧
        dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1))
      have hd : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        have H1 := (Finset.mem_filter.mp hj).2
        have H2 := (Finset.mem_filter.mp hj').2.1
        exact (not_lt_of_ge H1) H2
      have he : univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1)) = S ∪ T := by
        ext j
        simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
        constructor
        · intro H
          by_cases H' : dist (center i) (center j) ≤ R0*h*(2:ℝ)^m
          · exact Or.inl H'
          · exact Or.inr ⟨lt_of_not_ge H',H⟩
        · rintro (H | H)
          · exact H.trans (hmono m)
          · exact H.2
      rw [he,Finset.sum_union hd,Finset.sum_range_succ]
      change ∑ j ∈ S, |E i j| ≤ _ at ih
      have H := hfar i m
      change ∑ j ∈ T, |E i j| ≤ _ at H
      linarith
  let R := ∑ j, dist (center i) (center j)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R/(R0*h)) (by norm_num : (1:ℝ)<2)
  have hbound : ∀ j, dist (center i) (center j) ≤ R0*h*(2:ℝ)^m := by
    intro j
    have H : dist (center i) (center j) ≤ R := Finset.single_le_sum (f:=fun k ↦ dist (center i) (center k))
      (fun k _ ↦ dist_nonneg) (mem_univ j)
    calc
      _ ≤ R := H
      _ ≤ R0*h*(2:ℝ)^m := by
        have hprod := (div_lt_iff₀ (mul_pos hR0 hh)).mp hm
        linarith
  have he : univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^m) = Finset.univ := by
    ext j; simp [hbound]
  have H := hf m
  rw [he] at H
  apply H.trans
  have htel : ∀ n : ℕ, (∑ k ∈ range n, q^k) * (1-q) = 1-q^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring
  have hgeom : (∑ k ∈ range m, q^k) ≤ 1/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
    rw [htel]
    have H := pow_nonneg hq0 m
    linarith
  have H' := mul_le_mul_of_nonneg_left hgeom hB
  rw [mul_one_div] at H'
  linarith

/-- Constant in the full block interaction bound, independent of the block mesh. -/
def boundConstant (D R0 C α : ℝ) : ℝ :=
  6 * (2*(R0+D)^2*C + (2*(2*R0+D)^2*C*R0^(α-4))/(1-(2:ℝ)^(α-2)))

theorem block_interaction_bound (μ : Measure β) [IsFiniteMeasure μ]
    (center : ι → β) (cell : ι → Set β) (E : ι → ι → ℝ)
    {h D R0 C α : ℝ} (hh : 0 < h) (hD : 0 ≤ D) (hR0 : 0 < R0)
    (hC : 0 ≤ C) (_hα : 0 < α) (hα2 : α < 2)
    (hmeas : ∀ i, MeasurableSet (cell i))
    (hdisj : Pairwise (fun i j ↦ AEDisjoint μ (cell i) (cell j)))
    (hmass : ∀ i, μ.real (cell i) = h^2/6)
    (hcontain : ∀ i, cell i ⊆ closedBall (center i) (D*h))
    (hcap : ∀ i r, 0 ≤ r → μ.real (closedBall (center i) r) ≤ r^2/4)
    (hcard : (Fintype.card ι : ℝ) ≤ 6/h^2)
    (hnear : ∀ i j, dist (center i) (center j) ≤ R0*h → |E i j| ≤ C*h^(4+α))
    (hfar : ∀ i j, R0*h < dist (center i) (center j) →
      |E i j| ≤ C*h^8*(dist (center i) (center j))^(α-4)) :
    ∑ i, ∑ j, |E i j| ≤ boundConstant D R0 C α * h^(2+α) := by
  classical
  let A : ℝ := 2*(R0+D)^2*C
  let B : ℝ := 2*(2*R0+D)^2*C*R0^(α-4)
  let q : ℝ := (2:ℝ)^(α-2)
  let H : ℝ := h^(4+α)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 < H := Real.rpow_pos_of_pos hh _
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have nearSum : ∀ i, ∑ j ∈ univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h),
      |E i j| ≤ A*H := by
    intro i
    let S : Finset ι := univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h)
    have hcount := cap_count μ center cell hh hD hmeas hdisj hmass hcontain hcap i (R0*h) (by positivity)
    rw [mul_div_cancel_right₀ R0 hh.ne'] at hcount
    change (S.card:ℝ) ≤ 2*(R0+D)^2 at hcount
    calc
      ∑ j ∈ S, |E i j| ≤ ∑ j ∈ S, C*H := by
        apply Finset.sum_le_sum
        intro j hj
        exact hnear i j (Finset.mem_filter.mp hj).2
      _ = (S.card:ℝ)*(C*H) := by simp
      _ ≤ 2*(R0+D)^2*(C*H) := mul_le_mul_of_nonneg_right hcount (mul_nonneg hC hH.le)
      _ = A*H := by dsimp [A]; ring
  have farSum : ∀ i m, ∑ j ∈ univ.filter
      (fun j ↦ R0*h*(2:ℝ)^m < dist (center i) (center j) ∧
        dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1)), |E i j| ≤ (B*H)*q^m := by
    intro i m
    let S : Finset ι := univ.filter (fun j ↦ R0*h*(2:ℝ)^m < dist (center i) (center j) ∧
        dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1))
    let P : ℝ := (2:ℝ)^m
    have hP : 0 < P := by dsimp [P]; positivity
    have hP1 : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ (by norm_num)
    have hs : S ⊆ univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1)) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨mem_univ _,(Finset.mem_filter.mp hj).2.2⟩
    have hcard' : (S.card:ℝ) ≤ ((univ.filter (fun j ↦ dist (center i) (center j) ≤ R0*h*(2:ℝ)^(m+1))).card:ℝ) := by exact_mod_cast Finset.card_le_card hs
    have hcount := hcard'.trans (cap_count μ center cell hh hD hmeas hdisj hmass hcontain hcap i (R0*h*(2:ℝ)^(m+1)) (by positivity))
    have hj : R0*h*(2:ℝ)^(m+1)/h+D = 2*R0*P+D := by dsimp [P]; rw [pow_succ]; field_simp
    rw [hj] at hcount
    have hp : 2*R0*P+D ≤ (2*R0+D)*P := by nlinarith only [mul_nonneg hD (sub_nonneg.mpr hP1)]
    have hc : (S.card:ℝ) ≤ 2*(2*R0+D)^2 * P^2 := by
      calc
        _ ≤ 2*(2*R0*P+D)^2 := hcount
        _ ≤ 2*((2*R0+D)*P)^2 := by gcongr
        _ = _ := by ring
    have hbound : ∀ j ∈ S, |E i j| ≤ C*h^8*(R0*h*P)^(α-4) := by
      intro j hj
      obtain ⟨H1,H2⟩ := (Finset.mem_filter.mp hj).2
      have hp0 : 0 < R0*h*P := by positivity
      have hp2 : R0*h ≤ R0*h*P := by nlinarith only [mul_nonneg (mul_nonneg hR0.le hh.le) (sub_nonneg.mpr hP1)]
      exact (hfar i j (hp2.trans_lt H1)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp0 H1.le (by linarith)) (by positivity))
    calc
      ∑ j ∈ S, |E i j| ≤ ∑ _j ∈ S, C*h^8*(R0*h*P)^(α-4) := Finset.sum_le_sum hbound
      _ = (S.card:ℝ)*(C*h^8*(R0*h*P)^(α-4)) := by simp
      _ ≤ (2*(2*R0+D)^2 * P^2)*(C*h^8*(R0*h*P)^(α-4)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (B*H)*q^m := by
        dsimp [B,H,q]
        rw [Real.mul_rpow (mul_nonneg hR0.le hh.le) hP.le,
          Real.mul_rpow hR0.le hh.le]
        have heh : h^8*h^(α-4) = h^(4+α) := by
          rw [← Real.rpow_natCast h 8, ← Real.rpow_add hh]
          congr 1; push_cast; ring
        have hep : P^2*P^(α-4) = ((2:ℝ)^(α-2)) ^ m := by
          rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP]
          have he : (2:ℝ)+(α-4)=α-2 := by ring
          rw [Nat.cast_ofNat,he]
          dsimp [P]
          rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
            Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        calc
          _ = 2*(2*R0+D)^2*C*R0^(α-4)*(h^8*h^(α-4))*(P^2*P^(α-4)) := by ring
          _ = _ := by rw [heh,hep]
  have hs : ∀ i, ∑ j, |E i j| ≤ (A+B/(1-q))*H := by
    intro i
    have H' := dyadic_rows center E h R0 (A*H) (B*H) q hh hR0
      (mul_nonneg hA hH.le) (mul_nonneg hB hH.le) hq0.le hq1 nearSum farSum i
    convert H' using 1 ; ring
  calc
    ∑ i, ∑ j, |E i j| ≤ ∑ _i : ι, (A+B/(1-q))*H := by
      apply Finset.sum_le_sum
      intro i _
      exact hs i
    _ = (Fintype.card ι : ℝ)*((A+B/(1-q))*H) := by simp
    _ ≤ (6/h^2)*((A+B/(1-q))*H) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (add_nonneg hA (div_nonneg hB (sub_nonneg.mpr hq1.le))) hH.le)
    _ = boundConstant D R0 C α * h^(2+α) := by
      unfold boundConstant
      have he : h^(2+α)*h^2 = H := by
        dsimp [H]
        rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh]
        congr 1; push_cast; ring
      rw [← he]
      dsimp [A,B,q]
      field_simp

#print axioms cap_count
#print axioms dyadic_rows
#print axioms block_interaction_bound

section ActualSphere
open MeasureTheory.Measure
open scoped InnerProductSpace
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Normalized surface measure on the actual unit sphere. -/
def sphereProb : Measure (sphere (0:V) 1) :=
  ENNReal.ofReal ((4*Real.pi)⁻¹) • (volume : Measure V).toSphere

theorem sphereProb_univ (hd : Module.finrank ℝ V = 3) :
    sphereProb V univ = 1 := by
  have H := DistanceVariance.Height3.three_sphere_mass (E:=V) hd
  rw [measureReal_def] at H
  have hp : 0 < 4*Real.pi := by positivity
  have hfin : (volume : Measure V).toSphere univ ≠ ∞ := by
    intro he
    rw [he,ENNReal.toReal_top] at H
    linarith
  have he := ENNReal.ofReal_toReal hfin
  rw [H] at he
  rw [sphereProb,smul_apply,smul_eq_mul,← he,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem sphereProb_isFiniteMeasure (hd : Module.finrank ℝ V=3) :
    IsFiniteMeasure (sphereProb V) := ⟨by rw [sphereProb_univ V hd]; exact ENNReal.one_lt_top⟩

/-- Exact cap area for chord radius between zero and the diameter. -/
theorem sphere_cap_exact (hd : Module.finrank ℝ V = 3)
    (x : sphere (0:V) 1) {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) :
    (sphereProb V).real (closedBall x r) = r^2/4 := by
  let e : V := x
  have he : ‖e‖=1 := by simp [e]
  let f : sphere (0:V) 1 → ℝ := fun u ↦ ⟪e,(u:V)⟫_ℝ
  have hf : Measurable f := by unfold f; fun_prop
  let t : ℝ := 1-r^2/2
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
  have ht2 : -1 ≤ t := by dsimp [t]; nlinarith only [mul_nonneg (sub_nonneg.mpr hr2) (show 0≤2+r by positivity)]
  have heq : closedBall x r = f ⁻¹' Icc t 1 := by
    ext y
    have hy : ‖(y:V)‖=1 := by simp
    have hdist : dist (y:V) e ^ 2 = 2-2*f y := by
      rw [dist_eq_norm,norm_sub_sq_real,hy,he,show ⟪(y:V),e⟫_ℝ=f y by exact real_inner_comm _ _]
      ring
    have hi : f y ≤ 1 := by
      dsimp [f]
      calc
        _ ≤ ‖e‖*‖(y:V)‖ := real_inner_le_norm _ _
        _ = 1 := by simp [he,hy]
    change dist y x ≤ r ↔ t ≤ f y ∧ f y ≤ 1
    change dist (y:V) e ≤ r ↔ _
    constructor
    · intro H
      refine ⟨?_,hi⟩
      have H' := pow_le_pow_left₀ dist_nonneg H 2
      dsimp [t]
      linarith [hdist]
    · rintro ⟨H,_⟩
      by_contra hn
      have hlt : r < dist (y:V) e := lt_of_not_ge hn
      have H' : r^2 < dist (y:V) e ^ 2 := by
        have hp := mul_pos (sub_pos.mpr hlt) (show 0 < dist (y:V) e+r by linarith)
        nlinarith only [hp]
      dsimp [t] at H
      linarith [hdist]
  have H := DistanceVariance.Height3.three_uniform_height hd e he
  change Measure.map f (volume : Measure V).toSphere = _ at H
  rw [sphereProb,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),heq,
    measureReal_def,← Measure.map_apply hf measurableSet_Icc,H,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc]
  have hI : Icc t 1 ∩ Icc (-1:ℝ) 1 = Icc t 1 := by
    ext z
    simp
    intro hz hz1
    exact ⟨ht2.trans hz,hz1⟩
  rw [hI,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
  dsimp [t]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem sphere_cap_upper (hd : Module.finrank ℝ V = 3)
    (x : sphere (0:V) 1) {r : ℝ} (hr : 0 ≤ r) :
    (sphereProb V).real (closedBall x r) ≤ r^2/4 := by
  by_cases H : r ≤ 2
  · exact (sphere_cap_exact V hd x hr H).le
  · let _ := sphereProb_isFiniteMeasure V hd
    have hm := measureReal_mono (μ := sphereProb V) (subset_univ (closedBall x r))
    have he : (sphereProb V).real univ = 1 := by
      rw [measureReal_def,sphereProb_univ V hd,ENNReal.toReal_one]
    rw [he] at hm
    have h2 : (2:ℝ) ≤ r := le_of_lt (lt_of_not_ge H)
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 2
    linarith

theorem sphereProb_eq_normalized (hd : Module.finrank ℝ V=3) :
    sphereProb V =
      ((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere := by
  have H := DistanceVariance.Height3.three_sphere_mass (E:=V) hd
  rw [measureReal_def] at H
  have hfin : (volume : Measure V).toSphere univ ≠ ∞ := by
    intro he
    rw [he,ENNReal.toReal_top] at H
    linarith [Real.pi_pos]
  have he := ENNReal.ofReal_toReal hfin
  rw [H] at he
  rw [sphereProb,← he,ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Ambient pushforward of normalized surface area. This is the exact measure
used by the cube charts and in the cell counting argument. -/
def ambientSphereProb : Measure V :=
    Measure.map Subtype.val
      (((volume : Measure V).toSphere univ)⁻¹ • (volume : Measure V).toSphere)

theorem ambientSphereProb_univ (hd : Module.finrank ℝ V=3) :
    ambientSphereProb V univ = 1 := by
  rw [ambientSphereProb,← sphereProb_eq_normalized V hd,
    Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,sphereProb_univ V hd]

theorem ambientSphereProb_cap (hd : Module.finrank ℝ V=3) (x : V) (hx : ‖x‖=1)
    {r : ℝ} (hr : 0 ≤ r) :
    (ambientSphereProb V).real (closedBall x r) ≤ r^2/4 := by
  let z : sphere (0:V) 1 := ⟨x, by simpa [mem_sphere,dist_zero_right] using hx⟩
  have he : Subtype.val ⁻¹' closedBall x r = closedBall z r := by
    ext y
    rfl
  rw [ambientSphereProb,← sphereProb_eq_normalized V hd,measureReal_def,
    Measure.map_apply measurable_subtype_coe measurableSet_closedBall,he]
  exact sphere_cap_upper V hd z hr

theorem ambientSphereProb_isFiniteMeasure (hd : Module.finrank ℝ V=3) :
    IsFiniteMeasure (ambientSphereProb V) :=
  ⟨by rw [ambientSphereProb_univ V hd]; exact ENNReal.one_lt_top⟩

#print axioms ambientSphereProb_cap
#print axioms sphereProb_univ
#print axioms sphere_cap_exact
#print axioms sphere_cap_upper
end ActualSphere

end SphereSequence.BlockCount
