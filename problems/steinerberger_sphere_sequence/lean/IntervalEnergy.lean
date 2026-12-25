module

public import problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy
public import problems.steinerberger_sphere_sequence.lean.Prefix

@[expose] public section


noncomputable section
namespace SphereSequence
open MeasureTheory Metric Set Finset
open scoped ENNReal NNReal BigOperators

def intervalCounting (p : ℕ → Sphere3) (k r : ℕ) : Measure Sphere3 :=
  counting p (Ico k (k+r))

def intervalNorm (a : ℝ) (p : ℕ → Sphere3) (k r : ℕ) : ℝ :=
  Real.sqrt (defect a (intervalCounting p k r) ((r : ℝ≥0) • sigma))

instance intervalCounting_finite (p : ℕ → Sphere3) (k r : ℕ) :
    IsFiniteMeasure (intervalCounting p k r) := by unfold intervalCounting; infer_instance

lemma intervalCounting_mass (p : ℕ → Sphere3) (k r : ℕ) :
    intervalCounting p k r univ = r := by
  rw [intervalCounting,counting_mass,Nat.card_Ico]
  simp

lemma intervalCounting_add (p:ℕ→Sphere3) (k r s : ℕ) :
    intervalCounting p k (r+s) = intervalCounting p k r + intervalCounting p (k+r) s := by
  unfold intervalCounting counting
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive k (k+r) (k+r+s))]
  rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),Nat.add_assoc]

lemma intervalNorm_mass (p:ℕ→Sphere3) (k r : ℕ) :
    intervalCounting p k r univ = ((r:ℝ≥0) • sigma) univ := by
  rw [intervalCounting_mass]
  simp

lemma interval_defect (a:ℝ) (ha:0<a) (p:ℕ→Sphere3) (k r : ℕ) :
    defect a (intervalCounting p k r) ((r:ℝ≥0) • sigma) =
      (r:ℝ)^2*I a - ∑ i ∈ Ico k (k+r), ∑ j ∈ Ico k (k+r), dist (p i) (p j)^a := by
  unfold intervalCounting
  have hc : (Finset.Ico k (k+r)).card = r := by rw [Nat.card_Ico]; omega
  simpa only [hc] using empirical_defect a ha p (Ico k (k+r))

lemma intervalNorm_zero (a:ℝ) (ha:0<a) (p:ℕ→Sphere3) (k:ℕ) :
    intervalNorm a p k 0=0 := by
  unfold intervalNorm
  rw [interval_defect a ha]
  simp

lemma intervalNorm_add (a:ℝ) (ha:0≤a) (hneg:NegativeType (X:=Sphere3) a)
    (p:ℕ→Sphere3) (k r s : ℕ) :
    intervalNorm a p k (r+s) ≤ intervalNorm a p k r + intervalNorm a p (k+r) s := by
  unfold intervalNorm
  rw [intervalCounting_add, Nat.cast_add, add_smul]
  exact defect_triangle a ha hneg _ _ _ _ (intervalNorm_mass p k r) (intervalNorm_mass p (k+r) s)

lemma I_nonneg (a:ℝ) (ha:0<a) : 0≤I a := by
  unfold I
  exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)

lemma intervalNorm_tail_le (a:ℝ) (ha:0<a) (p:ℕ→Sphere3) (k r : ℕ) (hr:r≤6) :
    intervalNorm a p k r ≤ 6*Real.sqrt (I a) := by
  have hI := I_nonneg a ha
  have hs : 0≤∑ i ∈ Ico k (k+r), ∑ j ∈ Ico k (k+r), dist (p i) (p j)^a := by
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>Real.rpow_nonneg dist_nonneg _
  unfold intervalNorm
  rw [interval_defect a ha]
  have hR : (r:ℝ)≤6 := by exact_mod_cast hr
  calc
    Real.sqrt ((r:ℝ)^2*I a - _) ≤ Real.sqrt ((r:ℝ)^2*I a) := Real.sqrt_le_sqrt (sub_le_self _ hs)
    _ = r*Real.sqrt (I a) := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    _ ≤ 6*Real.sqrt (I a) := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)

/-- A bound for the actual discrepancy norm of all aligned blocks yields the
all-prefix estimate for ordered-pair energy.  The separate geometric block
estimate is the only premise, besides negative type of the distance kernel. -/
theorem prefix_energy_of_blocks (a:ℝ) (ha:0<a) (ha2:a<2)
    (hneg:NegativeType (X:=Sphere3) a) (p:ℕ→Sphere3) (C:ℝ) (hC:0≤C)
    (hblock : ∀ l m, intervalNorm a p (6*(l*4^m)) (6*4^m) ≤ C*((4:ℝ)^m)^(1/2-a/4)) :
    ∃ B:ℝ, 0≤B ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (p i) (p j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (p i) (p j)^a ≤ B*(n:ℝ)^(1-a/2) := by
  let β := 1/2-a/4
  have hβ : 0<β := by dsimp [β]; linarith
  obtain ⟨K,hK,hF⟩ := six_face_prefix (intervalNorm a p) C β (6*Real.sqrt (I a))
    hC hβ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (intervalNorm_zero a ha p)
    (intervalNorm_add a ha.le hneg p) hblock (fun k r hr => intervalNorm_tail_le a ha p k r hr.le)
  refine ⟨K^2,sq_nonneg K,?_⟩
  intro n
  have hd := hneg (intervalCounting p 0 n) ((n:ℝ≥0) • sigma) (intervalNorm_mass p 0 n)
  have he := interval_defect a ha p 0 n
  rw [zero_add,Nat.Ico_zero_eq_range] at he
  rw [← he]
  refine ⟨hd,?_⟩
  have hb := hF n
  unfold intervalNorm at hb
  have hb' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt hd,mul_pow] at hb'
  have hex : β*(2:ℝ)=1-a/2 := by dsimp [β]; ring
  have hp : ((n:ℝ)^β)^2 = (n:ℝ)^(1-a/2) := by
    calc
      ((n:ℝ)^β)^2 = ((n:ℝ)^β)^(2:ℝ) := by simp
      _ = (n:ℝ)^(β*2) := (Real.rpow_mul (by positivity) β 2).symm
      _ = _ := by rw [hex]
  rwa [hp] at hb'

/-- Undo normalization of counting mass in a discrepancy defect estimate
at mesh 2/2^m. -/
theorem norm_of_normalized_bound (a:ℝ) (p:ℕ→Sphere3) (k m:ℕ) (Q:ℝ) (hQ:0≤Q)
    (hbound : defect a (((6*4^m:ℕ):ℝ≥0)⁻¹ • intervalCounting p k (6*4^m)) sigma
      ≤ Q*(2/(2:ℝ)^m)^(2+a)) :
    intervalNorm a p k (6*4^m) ≤ 6*Real.sqrt Q*(2:ℝ)^(1+a/2)*((4:ℝ)^m)^(1/2-a/4) := by
  let r : ℕ := 6*4^m
  have hr : r≠0 := by dsimp [r]; positivity
  have hrp : 0<(r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hc : ((r:ℝ≥0)⁻¹ • ((r:ℝ≥0) • sigma))=sigma := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr : (r:ℝ≥0)≠0),one_smul]
  change defect a ((r:ℝ≥0)⁻¹ • intervalCounting p k r) sigma ≤ _ at hbound
  have hscale := defect_smul a ((r:ℝ≥0)⁻¹) (intervalCounting p k r) ((r:ℝ≥0) • sigma)
  rw [hc,NNReal.coe_inv,NNReal.coe_natCast] at hscale
  rw [hscale] at hbound
  have hz : (r:ℝ)⁻¹^2 > 0 := by positivity
  have hb : defect a (intervalCounting p k r) ((r:ℝ≥0) • sigma) ≤
      (r:ℝ)^2*(Q*(2/(2:ℝ)^m)^(2+a)) := by
    have hh := mul_le_mul_of_nonneg_left hbound (sq_nonneg (r:ℝ))
    have he : (r:ℝ)^2*((r:ℝ)⁻¹^2*defect a (intervalCounting p k r) ((r:ℝ≥0) • sigma)) =
        defect a (intervalCounting p k r) ((r:ℝ≥0) • sigma) := by
      field_simp [hrp.ne']
    rwa [he] at hh
  have hH : 0≤2/(2:ℝ)^m := by positivity
  have hs : Real.sqrt ((2/(2:ℝ)^m)^(2+a)) = (2/(2:ℝ)^m)^(1+a/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hH]
    congr 1; ring
  change Real.sqrt (defect a (intervalCounting p k r) ((r:ℝ≥0) • sigma)) ≤ _
  apply (Real.sqrt_le_sqrt hb).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hrp.le,Real.sqrt_mul hQ,hs]
  have hrval : (r:ℝ)=6*((4:ℝ)^m) := by dsimp [r]; push_cast; rfl
  rw [hrval]
  let x : ℝ := (2:ℝ)^m
  have hx : 0<x := by dsimp [x]; positivity
  have hfour : (4:ℝ)^m=x^2 := by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hfour]
  change 6*x^2*(Real.sqrt Q*(2/x)^(1+a/2)) ≤
    6*Real.sqrt Q*(2:ℝ)^(1+a/2)*(x^2)^(1/2-a/4)
  rw [Real.div_rpow (by norm_num) hx.le,← Real.rpow_natCast_mul hx.le]
  have hex : (2:ℝ)*(1/2-a/4)=2-(1+a/2) := by ring
  have hp : (x^2)^(1/2-a/4) = x^(2-(1+a/2)) := by
    rw [← Real.rpow_natCast_mul hx.le]; norm_num; rw [hex]
  -- First occurrence of the preceding rewrite has converted the right side.
  norm_num only [Nat.cast_ofNat]
  rw [hex, Real.rpow_sub hx,Real.rpow_two]
  apply le_of_eq
  ring

/-- The normalized estimate is needed only for m≥1; the six-point initial
blocks have a uniform elementary bound. -/
theorem prefix_energy_of_normalized_blocks (a:ℝ) (ha:0<a) (ha2:a<2)
    (hneg:NegativeType (X:=Sphere3) a) (p:ℕ→Sphere3) (Q:ℝ) (hQ:0≤Q)
    (hblock : ∀ l m, 1≤m → defect a (((6*4^m:ℕ):ℝ≥0)⁻¹ • intervalCounting p (6*(l*4^m)) (6*4^m)) sigma
      ≤ Q*(2/(2:ℝ)^m)^(2+a)) :
    ∃ B:ℝ, 0≤B ∧ ∀ n:ℕ,
      0 ≤ (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (p i) (p j)^a ∧
      (n:ℝ)^2*I a-∑ i ∈ range n, ∑ j ∈ range n, dist (p i) (p j)^a ≤ B*(n:ℝ)^(1-a/2) := by
  let C0 := 6*Real.sqrt (I a)
  let C1 := 6*Real.sqrt Q*(2:ℝ)^(1+a/2)
  have hc0 : 0≤C0 := by dsimp [C0]; positivity
  have hc1 : 0≤C1 := by dsimp [C1]; positivity
  apply prefix_energy_of_blocks a ha ha2 hneg p (C0+C1) (add_nonneg hc0 hc1)
  intro l m
  by_cases hm:m=0
  · subst m
    simp only [pow_zero,mul_one,Real.one_rpow]
    have hh := intervalNorm_tail_le a ha p (6*l) 6 le_rfl
    exact hh.trans (by dsimp [C0]; linarith)
  · have hh := norm_of_normalized_bound a p (6*(l*4^m)) m Q hQ (hblock l m (by omega))
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C1]; linarith) (Real.rpow_nonneg (by positivity) _))

#print axioms prefix_energy_of_blocks
#print axioms norm_of_normalized_bound
#print axioms prefix_energy_of_normalized_blocks
end SphereSequence
