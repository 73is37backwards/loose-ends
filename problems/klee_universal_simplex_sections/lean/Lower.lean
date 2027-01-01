module
public import problems.klee_universal_simplex_sections.lean.Model
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Option

@[expose] public section
namespace KleeSimilarity
noncomputable section
open Matrix
open scoped Matrix BigOperators Topology
open Filter Set

abbrev Coord (d : ℕ) := Option (Fin d)
abbrev Vertex (d : ℕ) := Option (Coord d)

def base (d : ℕ) : Coord d → (Coord d → ℝ)
  | none => 0
  | some i => fun j => if j = some i then 1 else 0

def apex (d : ℕ) (e : ℝ) : Coord d → ℝ
  | none => e
  | some _ => (d+1 : ℝ)⁻¹

def vertex (d : ℕ) (e : ℝ) : Vertex d → (Coord d → ℝ)
  | none => apex d e
  | some i => base d i

def flatA (d : ℕ) (e : ℝ) : Matrix (Vertex d) (Coord d) ℝ
  | none, none => -e⁻¹
  | none, some _ => 0
  | some none, none => ((d+1 : ℝ)*e)⁻¹
  | some none, some _ => 1
  | some (some _), none => ((d+1 : ℝ)*e)⁻¹
  | some (some i), some j => if i=j then -1 else 0

def flatB (d : ℕ) : Vertex d → ℝ
  | some none => 1
  | _ => 0

def slack {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι→ℝ) (x : κ→ℝ) (i : ι) :=
  b i - (A *ᵥ x) i

theorem slack_flat_apex (d : ℕ) (e : ℝ) (x : Coord d → ℝ) :
    slack (flatA d e) (flatB d) x none = e⁻¹ * x none := by
  simp [slack, Matrix.mulVec, dotProduct, Fintype.sum_option, flatA, flatB]

theorem slack_flat_zero (d : ℕ) (e : ℝ) (x : Coord d → ℝ) :
    slack (flatA d e) (flatB d) x (some none) =
      1 - ((d+1 : ℝ)*e)⁻¹ * x none - ∑ i : Fin d, x (some i) := by
  simp [slack, Matrix.mulVec, dotProduct, Fintype.sum_option, flatA, flatB]
  ring

theorem slack_flat_some (d : ℕ) (e : ℝ) (x : Coord d → ℝ) (i : Fin d) :
    slack (flatA d e) (flatB d) x (some (some i)) =
      x (some i) - ((d+1 : ℝ)*e)⁻¹ * x none := by
  simp [slack, Matrix.mulVec, dotProduct, Fintype.sum_option, flatA, flatB, ite_mul]
  ring

theorem flat_vertex_slack (d : ℕ) (e : ℝ) (he : e > 0) (i j : Vertex d) :
    slack (flatA d e) (flatB d) (vertex d e i) j = if i=j then 1 else 0 := by
  have hn : (d+1 : ℝ) ≠ 0 := by positivity
  have he' : e ≠ 0 := ne_of_gt he
  cases i with
  | none =>
    cases j with
    | none => simp [slack_flat_apex,vertex,apex,he']
    | some j =>
      cases j with
      | none =>
        simp [slack_flat_zero,vertex,apex,Finset.sum_const]
        field_simp
        ring
      | some j =>
        simp [slack_flat_some,vertex,apex]
        field_simp
        ring
  | some i =>
    cases j with
    | none =>
      rw [slack_flat_apex]
      cases i <;> simp [vertex,base]
    | some j =>
      cases i with
      | none =>
        cases j <;> simp [slack_flat_zero,slack_flat_some,vertex,base]
      | some i =>
        cases j with
        | none =>
          simp [slack_flat_zero,vertex,base,Finset.sum_ite_eq']
        | some j =>
          by_cases h : i=j
          · subst j
            simp [slack_flat_some,vertex,base]
          · simp [slack_flat_some,vertex,base,h,Ne.symm h]

theorem vertex_mem (d : ℕ) (e : ℝ) (he : e > 0) (i : Vertex d) :
    vertex d e i ∈ polytope (flatA d e) (flatB d) := by
  intro j
  have h := flat_vertex_slack d e he i j
  by_cases hij : i=j
  · subst i; simp at h; unfold slack at h; exact sub_nonneg.mp (by linarith)
  · rw [ite_eq_right hij] at h; unfold slack at h; exact sub_nonneg.mp (by linarith)


theorem flat_sum_slack (d : ℕ) (e : ℝ) (he : e > 0) (x : Coord d → ℝ) :
    ∑ i : Vertex d, slack (flatA d e) (flatB d) x i = 1 := by
  have hn : (d+1 : ℝ) ≠ 0 := by positivity
  have he' : e ≠ 0 := ne_of_gt he
  simp only [Fintype.sum_option, slack_flat_apex,slack_flat_zero,slack_flat_some,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem flat_bounded (d : ℕ) (e : ℝ) (he : e > 0) :
    CoordBounded (polytope (flatA d e) (flatB d)) := by
  refine ⟨max e 2, fun x hx j => ?_⟩
  have hn : (1:ℝ) ≤ d+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg d)
  have hnon (i : Vertex d) : 0 ≤ slack (flatA d e) (flatB d) x i := sub_nonneg.mpr (hx i)
  have hle (i : Vertex d) : slack (flatA d e) (flatB d) x i ≤ 1 := by
    rw [← flat_sum_slack d e he x]
    exact Finset.single_le_sum (f:=fun i => slack (flatA d e) (flatB d) x i)
      (fun i _ => hnon i) (Finset.mem_univ i)
  have hx0 : 0 ≤ x none := by
    have H := hnon none
    rw [slack_flat_apex] at H
    exact nonneg_of_mul_nonneg_right H (inv_pos.mpr he)
  have hx0' : x none ≤ e := by
    have H := hle none
    rw [slack_flat_apex,inv_mul_eq_div] at H
    simpa using (div_le_iff₀ he).mp H
  cases j with
  | none => rw [abs_of_nonneg hx0]; exact hx0'.trans (le_max_left ..)
  | some i =>
    have h0 := hnon (some (some i))
    have h1 := hle (some (some i))
    rw [slack_flat_some] at h0 h1
    have hnn : 0 ≤ ((d+1:ℝ)*e)⁻¹ * x none := mul_nonneg (by positivity) hx0
    have hnp : ((d+1:ℝ)*e)⁻¹ * x none ≤ 1 := by
      rw [inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < (d+1:ℝ)*e)]
      have := mul_le_mul_of_nonneg_right hn he.le
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x (some i))]
    exact (show x (some i) ≤ 2 by linarith).trans (le_max_right ..)

theorem flat_strict (d : ℕ) (e : ℝ) (he : e > 0) :
    StrictPoint (flatA d e) (flatB d) := by
  have hn : (d+1:ℝ) ≠ 0 := by positivity
  have hm : (d+2:ℝ) ≠ 0 := by positivity
  have he' := ne_of_gt he
  let x : Coord d → ℝ := fun i =>
    match i with
    | none => e/(d+2:ℝ)
    | some _ => (d+1:ℝ)⁻¹
  refine ⟨x, fun j => sub_pos.mp (show 0 < slack (flatA d e) (flatB d) x j from ?_)⟩
  have hval : slack (flatA d e) (flatB d) x j = (d+2:ℝ)⁻¹ := by
    cases j with
    | none =>
      rw [slack_flat_apex]
      simp [x]
      field_simp
    | some j =>
      cases j with
      | none =>
        rw [slack_flat_zero]
        simp [x,Finset.sum_const]
        field_simp
        ring
      | some i =>
        rw [slack_flat_some]
        simp [x]
        field_simp
        ring
  rw [hval]
  positivity

theorem slack_comb {ι κ J : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (b : ι→ℝ) (s : Finset J) (w : J→ℝ)
    (v : J → κ → ℝ) (hw : ∑ j ∈ s, w j = 1) (i : ι) :
    slack A b (∑ j ∈ s, w j • v j) i = ∑ j ∈ s, w j * slack A b (v j) i := by
  simp only [slack, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul, mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]

theorem slack_two {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι→ℝ)
    (x y : κ→ℝ) (t : ℝ) (i : ι) :
    slack A b ((1+t) • x + (-t) • y) i =
      (1+t)*slack A b x i - t*slack A b y i := by
  simp only [slack,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem slack_pull {ι κ τ : Type*} [Fintype κ] [Fintype τ]
    (A : Matrix ι τ ℝ) (b : ι→ℝ) (Q : Matrix τ κ ℝ) (δ : ℝ)
    (y : τ→ℝ) (x : κ→ℝ) (i : ι) :
    slack A b (y + δ • (Q *ᵥ x)) i =
      slack (δ • (A*Q)) (b-A*ᵥy) x i := by
  simp only [slack,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def small (k : ℕ) : ℝ := ((k : ℝ)+1)⁻¹
theorem small_pos (k : ℕ) : 0 < small k := by unfold small; positivity
theorem small_lim : Tendsto small atTop (𝓝 0) := by
  unfold small
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

/-- If every extrapolation through the midpoint violates at least one of a
finite list of inequalities, some inequality is tight at the midpoint and
strict at the point on the other side. -/
theorem finite_extrapolation {ι : Type*} [Finite ι] (c v : ι→ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hbad : ∀ t : ℝ, 0<t → ∃ i, (1+t)*c i - t*v i < 0) :
    ∃ i, c i = 0 ∧ 0 < v i := by
  by_contra! h
  have H (i : ι) : ∀ᶠ k in atTop, 0 ≤ (1+small k)*c i-small k*v i := by
    by_cases hci : c i = 0
    · have hvi := h i hci
      exact Eventually.of_forall fun k => by
        have := mul_nonpos_of_nonneg_of_nonpos (small_pos k).le hvi
        simp [hci]
        linarith
    · have hcp : 0<c i := lt_of_le_of_ne (hc i) (Ne.symm hci)
      have hlim : Tendsto (fun k => (1+small k)*c i-small k*v i) atTop (𝓝 (c i)) := by
        convert ((tendsto_const_nhds.add small_lim).mul tendsto_const_nhds).sub
          (small_lim.mul tendsto_const_nhds) using 1; simp
      filter_upwards [hlim.eventually (Ioi_mem_nhds hcp)] with k hk
      exact hk.le
  have hall := eventually_all.2 H
  obtain ⟨k,hk⟩ := hall.exists
  obtain ⟨i,hi⟩ := hbad (small k) (small_pos k)
  exact (not_lt_of_ge (hk i)) hi

/-- Each facet of the flattened simplex must be induced by at least one
ambient inequality; that inequality has strictly positive slack only
at the opposite vertex. -/
theorem flat_facet {ι : Type*} [Fintype ι] (d : ℕ) (e : ℝ) (he : e>0)
    (A : Matrix ι (Coord d) ℝ) (b : ι→ℝ)
    (hS : ∀ x, x ∈ polytope (flatA d e) (flatB d) ↔ x ∈ polytope A b)
    (j : Vertex d) :
    ∃ i : ι, 0 < slack A b (vertex d e j) i ∧
      ∀ k : Vertex d, k≠j → slack A b (vertex d e k) i = 0 := by
  classical
  let s : Finset (Vertex d) := Finset.univ.erase j
  have hs : s.card = d+1 := by
    simp [s,Finset.card_erase_of_mem, Fintype.card_option]
  let w : Vertex d → ℝ := fun _ => (d+1:ℝ)⁻¹
  have hw : ∑ k ∈ s, w k = 1 := by
    simp [w,hs,show (d+1:ℝ) ≠ 0 by positivity]
  let c : Coord d → ℝ := ∑ k ∈ s, w k • vertex d e k
  have hcs (i : Vertex d) : 0 ≤ slack (flatA d e) (flatB d) c i := by
    rw [slack_comb _ _ _ _ _ hw]
    apply Finset.sum_nonneg
    intro k hk
    rw [flat_vertex_slack d e he]
    split <;> simp [w]; positivity
  have hct : c ∈ polytope (flatA d e) (flatB d) := fun i => sub_nonneg.mp (hcs i)
  have htight : slack (flatA d e) (flatB d) c j = 0 := by
    rw [slack_comb _ _ _ _ _ hw]
    apply Finset.sum_eq_zero
    intro k hk
    rw [flat_vertex_slack d e he,ite_eq_right (Finset.mem_erase.mp hk).1,mul_zero]
  have hnon (i : ι) : 0 ≤ slack A b c i := sub_nonneg.mpr ((hS c).mp hct i)
  have hh t (ht : 0<t) :
      ∃ i : ι, (1+t)*slack A b c i - t*slack A b (vertex d e j) i < 0 := by
    let x := (1+t) • c + (-t) • vertex d e j
    have hbad : slack (flatA d e) (flatB d) x j < 0 := by
      rw [slack_two,htight,flat_vertex_slack d e he]
      simp
      linarith
    have hout : x ∉ polytope A b := by
      intro hx
      exact (not_le_of_gt hbad) (sub_nonneg.mpr ((hS x).mpr hx j))
    simp only [polytope,Set.mem_ofPred_eq,not_forall,not_le] at hout
    obtain ⟨i,hi⟩ := hout
    refine ⟨i,?_⟩
    rw [← slack_two]
    exact sub_neg.mpr hi
  obtain ⟨i,hi,hpos⟩ := finite_extrapolation
    (fun i => slack A b c i) (fun i => slack A b (vertex d e j) i) hnon hh
  refine ⟨i,hpos,fun k hk => ?_⟩
  rw [slack_comb _ _ _ _ _ hw] at hi
  have H : ∀ k ∈ s, 0 ≤ w k * slack A b (vertex d e k) i := by
    intro k hk
    exact mul_nonneg (by dsimp [w]; positivity)
      (sub_nonneg.mpr ((hS _).mp (vertex_mem d e he k) i))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg H).mp hi k (by simp [s,hk])
  exact (mul_eq_zero.mp hz).resolve_left (by dsimp [w]; positivity)


/-- The selected ambient row has positive slack at exactly one vertex. -/
theorem ambient_facet {ι τ : Type*} [Fintype ι] [Fintype τ] (d : ℕ) (e : ℝ) (he : e>0)
    (A : Matrix ι τ ℝ) (b : ι→ℝ) (Q : Matrix τ (Coord d) ℝ) (δ : ℝ) (y : τ→ℝ)
    (hS : ∀ x, x ∈ polytope (flatA d e) (flatB d) ↔ y+δ • (Q*ᵥx) ∈ polytope A b)
    (j : Vertex d) :
    ∃ i : ι, 0 < slack A b (y+δ • (Q*ᵥvertex d e j)) i ∧
      ∀ k : Vertex d, k≠j → slack A b (y+δ • (Q*ᵥvertex d e k)) i = 0 := by
  let C := δ • (A*Q)
  let c := b-A*ᵥy
  have H (x : Coord d → ℝ) : x ∈ polytope (flatA d e) (flatB d) ↔ x ∈ polytope C c := by
    rw [hS]
    constructor <;> intro hx i
    · have h : 0 ≤ slack A b (y+δ • (Q*ᵥx)) i := sub_nonneg.mpr (hx i)
      rw [slack_pull] at h
      exact sub_nonneg.mp h
    · have h : 0 ≤ slack (δ • (A*Q)) (b-A*ᵥy) x i := sub_nonneg.mpr (hx i)
      rw [← slack_pull A b Q δ y x i] at h
      exact sub_nonneg.mp h
  obtain ⟨i,hi,hzero⟩ := flat_facet d e he C c H j
  refine ⟨i,?_,fun k hk => ?_⟩
  · rw [slack_pull]; exact hi
  · rw [slack_pull]; exact hzero k hk

theorem col_bound {τ κ : Type*} [Fintype τ] [Fintype κ] [DecidableEq κ]
    (Q : Matrix τ κ ℝ) (hQ : Qᵀ*Q=1) (i : τ) (j : κ) : |Q i j| ≤ 1 := by
  have H := congrFun (congrFun hQ j) j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at H
  have h := Finset.single_le_sum (f:=fun i => Q i j*Q i j)
    (fun i _ => mul_self_nonneg (Q i j)) (Finset.mem_univ i)
  rw [H] at h
  rw [abs_le]
  constructor <;> nlinarith

theorem product_col_bound {ι τ κ : Type*} [Fintype τ] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι τ ℝ) (Q : Matrix τ κ ℝ) (hQ : Qᵀ*Q=1)
    (i : ι) (j : κ) :
    |(A*Q) i j| ≤ ∑ t, |A i t| := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (col_bound Q hQ t j)

theorem base_mulVec {τ : Type*} (d : ℕ) (Q : Matrix τ (Coord d) ℝ)
    (j : Fin d) (i : τ) : (Q*ᵥbase d (some j)) i = Q i (some j) := by
  simp [Matrix.mulVec,dotProduct,base,mul_ite]

theorem apex_mulVec {τ : Type*} (d : ℕ) (Q : Matrix τ (Coord d) ℝ) (e : ℝ)
    (i : τ) : (Q*ᵥapex d e) i =
      e * Q i none + (d+1:ℝ)⁻¹ * ∑ j : Fin d, Q i (some j) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,apex,Finset.mul_sum]
  ring_nf
  simp only [mul_comm]

theorem δ_bound {ι : Type*} [Fintype ι] (d D : ℕ) (hd : 0<d)
    (A : Matrix ι (Fin D) ℝ) (b : ι→ℝ) (R : ℝ) (hR : 0≤R)
    (hbound : ∀ x ∈ polytope A b, ∀ i, |x i| ≤ R)
    (e : ℝ) (he : e>0) (Q : Matrix (Fin D) (Coord d) ℝ) (δ : ℝ) (hδ : 0<δ)
    (y : Fin D→ℝ) (hQ : Qᵀ*Q=1)
    (hS : ∀ x, x ∈ polytope (flatA d e) (flatB d) ↔ y+δ • (Q*ᵥx) ∈ polytope A b) :
    δ ≤ 2*R*(D+1:ℝ) := by
  let j : Fin d := ⟨0,hd⟩
  have hy : y ∈ polytope A b := by
    have H := (hS _).mp (vertex_mem d e he (some none))
    simpa [vertex,base] using H
  have hz : y+δ • (Q*ᵥbase d (some j)) ∈ polytope A b :=
    (hS _).mp (vertex_mem d e he (some (some j)))
  have hb (i : Fin D) : |δ * Q i (some j)| ≤ 2*R := by
    have h1 := hbound y hy i
    have h2 := hbound _ hz i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,base_mulVec] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have H := congrFun (congrFun hQ (some j)) (some j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at H
  have hsq : ∑ i : Fin D, (δ * Q i (some j))^2 = δ^2 := by
    calc
      _ = ∑ i : Fin D, δ^2 * (Q i (some j)*Q i (some j)) := by
        apply Finset.sum_congr rfl; intro i hi; ring
      _ = _ := by rw [← Finset.mul_sum,H,mul_one]
  have hle : δ^2 ≤ (D:ℝ)*(2*R)^2 := by
    rw [← hsq]
    calc
      _ ≤ ∑ _ : Fin D, (2*R)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := hb i
        rw [abs_le] at h
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith : 0≤2*R + δ*Q i (some j))]
      _ = _ := by simp
  have hD : (D:ℝ) ≤ (D+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) D]
  have hle' := hle.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg (2*R)))
  have htarget : 0 ≤ 2*R*(D+1:ℝ) := by positivity
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < δ+2*R*(D+1:ℝ))]

/-- Algebra on the apex and base vertices of the flattened simplex. -/
theorem slack_diag_bounds {ι τ : Type*} [Fintype τ] (d : ℕ) (e : ℝ) (he : 0<e)
    (A : Matrix ι τ ℝ) (b : ι→ℝ)
    (Q : Matrix τ (Coord d) ℝ) (hQ : Qᵀ*Q=1)
    (δ : ℝ) (hδ : 0<δ) (y : τ→ℝ) (j : Vertex d) (i : ι)
    (hp : 0<slack A b (y+δ • (Q*ᵥvertex d e j)) i)
    (hz : ∀ k : Vertex d, k≠j → slack A b (y+δ • (Q*ᵥvertex d e k)) i=0) :
    (|slack A b y i| ≤ δ * (d+1:ℝ) * e * ∑ t : τ, |A i t|) ∧
      ∀ l : Fin d, |(A*Q) i (some l)| ≤ (d+1:ℝ)*e*∑ t : τ, |A i t| := by
  classical
  let C := A*Q
  let h := slack A b y i
  let S (v : Vertex d) := slack A b (y+δ • (Q*ᵥvertex d e v)) i
  have hs0 (k : Vertex d) : S k = if k=j then S j else 0 := by
    by_cases h : k=j
    · simp [h]
    · simp [h,S,hz k h]
  have hsJ : 0<S j := hp
  have heval (v : Coord d → ℝ) :
      slack A b (y+δ • (Q*ᵥv)) i = h-δ*(C*ᵥv) i := by
    simp only [h,slack,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,C]
    ring
  have hb0 : S (some none) = h := by dsimp only [S,vertex]; rw [heval]; simp [base]
  have hb (k : Fin d) : S (some (some k)) = h-δ*C i (some k) := by
    dsimp only [S,vertex]; rw [heval,base_mulVec]
  have ha : S none = h-δ*(e*C i none+(d+1:ℝ)⁻¹*∑ k : Fin d,C i (some k)) := by
    dsimp only [S,vertex]; rw [heval,apex_mulVec]
  have hsum : ∑ v : Coord d, S (some v) =
      (d+1:ℝ)*h-δ*∑ k : Fin d,C i (some k) := by
    simp only [Fintype.sum_option,hb0,hb,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    ring
  have hbalance : S none = (d+1:ℝ)⁻¹*(∑ v : Coord d,S (some v))-δ*e*C i none := by
    rw [hsum,ha]
    field_simp
    ring
  have hbases : ∑ v : Coord d, S (some v) = if j=none then 0 else S j := by
    calc
      _ = ∑ v : Coord d, if some v=j then S j else 0 := Finset.sum_congr rfl (fun v _ => hs0 (some v))
      _ = _ := by cases j <;> simp
  have hdiag : S j ≤ δ * (d+1:ℝ)*e*∑ t : τ, |A i t| := by
    have hn : (0:ℝ)<d+1 := by positivity
    have hC := product_col_bound A Q hQ i none
    change |C i none| ≤ _ at hC
    rw [abs_le] at hC
    rw [hbases] at hbalance
    cases j with
    | none =>
      simp only [ite_true, mul_zero,zero_sub] at hbalance
      have h1 : S none ≤ δ*e*∑ t : τ, |A i t| := by
        rw [hbalance,←mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith : -C i none ≤ ∑ t : τ, |A i t|) (mul_nonneg hδ.le he.le)
      have hn' : 1 ≤ (d+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg d)
      have hmul := mul_le_mul_of_nonneg_right hn' (show 0≤δ*e*∑ t : τ, |A i t| by positivity)
      exact h1.trans (by nlinarith)
    | some j =>
      simp only [Option.some_ne_none,ite_false] at hbalance
      rw [hs0 none] at hbalance
      simp at hbalance
      have heq : S (some j) = (d+1:ℝ)*δ*e*C i none := by
        field_simp at hbalance
        linarith
      rw [heq]
      calc
        _ ≤ ((d+1:ℝ)*δ*e)*∑ t : τ, |A i t| := mul_le_mul_of_nonneg_left hC.2 (by positivity)
        _ = _ := by ring
  constructor
  · change |h| ≤ _
    rw [← hb0,hs0 (some none)]
    split
    · rw [abs_of_pos hsJ]; exact hdiag
    · simp; positivity
  · intro l
    have hdiff : δ*C i (some l) = S (some none)-S (some (some l)) := by
      rw [hb0,hb]; ring
    have hnon (k : Vertex d) : 0≤S k := by rw [hs0 k]; split <;> positivity
    have hmax (k : Vertex d) : S k≤S j := by rw [hs0 k]; split <;> linarith
    have hdiff' : |δ*C i (some l)| ≤ S j := by
      rw [hdiff,abs_le]
      constructor <;> linarith [hnon (some none),hnon (some (some l)),
        hmax (some none),hmax (some (some l))]
    rw [abs_mul,abs_of_pos hδ] at hdiff'
    have h := hdiff'.trans hdiag
    change |C i (some l)| ≤ _
    exact (le_of_mul_le_mul_left (by nlinarith : δ*|C i (some l)| ≤
      δ*((d+1:ℝ)*e*∑ t : τ, |A i t|)) hδ)

theorem independent_blocks {J K τ : Type*} [Fintype J] [Fintype K] [DecidableEq K] [Fintype τ]
    (A : Matrix J τ ℝ) (X : J→τ→ℝ) (U : K→τ→ℝ)
    (hdiag : ∀ j, (A*ᵥX j) j ≠ 0)
    (hoff : ∀ i j, j≠i → (A*ᵥX j) i = 0)
    (horth : ∀ i k, (A*ᵥU k) i = 0)
    (hGram : ∀ i j, U i ⬝ᵥ U j = if i=j then 1 else 0) :
    LinearIndependent ℝ (Sum.elim X U) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have H : (∑ j : J, g (Sum.inl j) • X j) +
      (∑ k : K, g (Sum.inr k) • U k) = 0 := by
    simpa [Fintype.sum_sum_type] using hg
  have hleft (j : J) : g (Sum.inl j) = 0 := by
    have H' := congrFun (congrArg (fun x => A*ᵥx) H) j
    simp only [Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_zero,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,horth,
      mul_zero,Finset.sum_const_zero,add_zero] at H'
    have hsingle : (∑ k : J, g (Sum.inl k) * (A *ᵥ X k) j) =
        g (Sum.inl j) * (A *ᵥ X j) j := by
      apply Finset.sum_eq_single j
      · intro k hk hkj; rw [hoff j k hkj,mul_zero]
      · simp
    rw [hsingle] at H'
    exact (mul_eq_zero.mp H').resolve_right (hdiag j)
  have Hr : (∑ k : K, g (Sum.inr k) • U k)=0 := by simpa [hleft] using H
  have hright (j : K) : g (Sum.inr j) = 0 := by
    have H' := congrArg (fun x => U j ⬝ᵥ x) Hr
    simp only [dotProduct_sum,dotProduct_smul,dotProduct_zero,
      smul_eq_mul,hGram,mul_ite,mul_one,mul_zero] at H'
    simpa using H'
  intro i
  cases i with
  | inl j => exact hleft j
  | inr j => exact hright j

theorem tends_sum {J : Type*} (s : Finset J) (f : J→ℕ→ℝ) (v : J→ℝ)
    (h : ∀ i∈s, Tendsto (f i) atTop (𝓝 (v i))) :
    Tendsto (fun k => ∑ i∈s, f i k) atTop (𝓝 (∑ i∈s,v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert,ha] using h1.add h2

theorem abs_squeeze {f g : ℕ→ℝ} (h : ∀ n, |f n|≤g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun k => abs_nonneg _) h hg

theorem flat_simplex_lower {ι : Type*} [Fintype ι] (d D : ℕ) (hd : 0<d)
    (A : Matrix ι (Fin D) ℝ) (b : ι→ℝ)
    (hbounded : CoordBounded (polytope A b))
    (hall : ∀ e : ℝ, 0<e → SimilarSection (polytope (flatA d e) (flatB d)) (polytope A b)) :
    2*(d+1) ≤ D := by
  classical
  obtain ⟨R0,hR0⟩ := hbounded
  let R := max R0 0
  have hR : 0≤R := le_max_right ..
  have hbound x (hx : x ∈ polytope A b) i : |x i|≤R := (hR0 x hx i).trans (le_max_left ..)
  choose Q δ y hQ hδ hS using fun k => hall (small k) (small_pos k)
  have hy k : y k ∈ polytope A b := by
    have h := (hS k _).mp (vertex_mem d (small k) (small_pos k) (some none))
    simpa [vertex,base] using h
  have hD k := δ_bound d D hd A b R hR hbound (small k) (small_pos k) (Q k) (δ k)
    (hδ k) (y k) (hQ k) (hS k)
  let X (k : ℕ) (j : Vertex d) := y k + δ k • (Q k *ᵥ vertex d (small k) j)
  choose pick hp hz using fun k j => ambient_facet d (small k) (small_pos k) A b
    (Q k) (δ k) (y k) (hS k) j
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber pick
  have hi : (pick ⁻¹' {r}).Infinite := Set.infinite_coe_iff.mp hr
  have hnext (k : ℕ) : ∃ u, pick u = r ∧ k ≤ u := by
    obtain ⟨u,hu,hu'⟩ := hi.exists_notMem_finset (Finset.range k)
    refine ⟨u,hu,?_⟩
    simpa using hu'
  choose next hnext hge using hnext
  have hnextLim : Tendsto next atTop atTop := tendsto_atTop_mono hge tendsto_id
  let CQ : Set (Fin D → Coord d → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Icc (-1) 1))
  let CY : Set (Fin D → ℝ) := Set.pi Set.univ (fun _ => Icc (-R) R)
  have hcQ : IsCompact CQ := by
    simpa [CQ,Set.pi] using (isCompact_pi_infinite (ι:=Fin D)
      (X:=fun _ => Coord d→ℝ) (s:=fun _ => {x | ∀ j : Coord d, x j ∈ Icc (-1:ℝ) 1})
      (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc))
  have hcY : IsCompact CY := by
    change IsCompact {x : Fin D→ℝ | ∀ i∈Set.univ, x i ∈ Icc (-R) R}
    simp only [Set.mem_univ,forall_const]
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hseq (k : ℕ) : (Q (next k), y (next k)) ∈ CQ ×ˢ CY := by
    refine ⟨?_,?_⟩
    · intro i hi j hj
      exact abs_le.mp (col_bound (Q (next k)) (hQ (next k)) i j)
    · intro i hi
      exact abs_le.mp (hbound (y (next k)) (hy (next k)) i)
  obtain ⟨z,hzC,φ,hφ,hlim⟩ := (hcQ.prod hcY).tendsto_subseq hseq
  rw [nhds_prod_eq] at hlim
  let idx k := next (φ k)
  have hidx : Tendsto idx atTop atTop := hnextLim.comp hφ.tendsto_atTop
  have hε : Tendsto (fun k => small (idx k)) atTop (𝓝 0) := small_lim.comp hidx
  have hqLim (i : Fin D) (j : Coord d) :
      Tendsto (fun k => Q (idx k) i j) atTop (𝓝 (z.1 i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim.fst i) j
  have hyLim (i : Fin D) : Tendsto (fun k => y (idx k) i) atTop (𝓝 (z.2 i)) :=
    tendsto_pi_nhds.1 hlim.snd i
  have hp' k j : 0 < slack A b (X (idx k) j) (r j) := by
    have h := hp (idx k) j
    change 0<slack A b (X (idx k) j) (pick (idx k) j) at h
    simpa [idx,hnext] using h
  have hz' k j v (hv : v≠j) : slack A b (X (idx k) v) (r j)=0 := by
    have h := hz (idx k) j v hv
    change slack A b (X (idx k) v) (pick (idx k) j)=0 at h
    simpa [idx,hnext] using h
  have hbnd k j := slack_diag_bounds d (small (idx k)) (small_pos _) A b (Q (idx k))
    (hQ _) (δ (idx k)) (hδ _) (y (idx k)) j (r j) (hp' k j) (hz' k j)
  have Hcenter (j : Vertex d) : slack A b z.2 (r j) = 0 := by
    have hs : Tendsto (fun k => slack A b (y (idx k)) (r j)) atTop (𝓝 0) := by
      let C := (2*R*(D+1:ℝ))*(d+1:ℝ)*∑ t : Fin D, |A (r j) t|
      have hC : ∀ k, |slack A b (y (idx k)) (r j)| ≤ C*small (idx k) := by
        intro k
        refine (hbnd k j).1.trans ?_
        have hnon : 0≤(d+1:ℝ)*small (idx k)*∑ t : Fin D, |A (r j) t| :=
          mul_nonneg (mul_nonneg (by positivity) (small_pos (idx k)).le)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have h := mul_le_mul_of_nonneg_right (hD (idx k)) hnon
        dsimp [C] at *
        nlinarith
      apply abs_squeeze hC
      simpa using tendsto_const_nhds.mul hε
    have hs' : Tendsto (fun k => slack A b (y (idx k)) (r j)) atTop
        (𝓝 (slack A b z.2 (r j))) := by
      unfold slack Matrix.mulVec dotProduct
      exact tendsto_const_nhds.sub (tends_sum Finset.univ _ _ (fun i _ =>
        tendsto_const_nhds.mul (hyLim i)))
    exact tendsto_nhds_unique hs' hs
  have Hthick (j : Vertex d) (l : Fin d) : (∑ i : Fin D,A (r j) i * z.1 i (some l)) = 0 := by
    have ht : Tendsto (fun k => (A*Q (idx k)) (r j) (some l)) atTop (𝓝 0) := by
      let C := (d+1:ℝ)*∑ t : Fin D, |A (r j) t|
      have hC : ∀ k, |(A*Q (idx k)) (r j) (some l)|≤C*small (idx k) := by
        intro k
        exact ((hbnd k j).2 l).trans (by dsimp [C]; ring_nf; exact le_rfl)
      apply abs_squeeze hC
      simpa using tendsto_const_nhds.mul hε
    have ht' : Tendsto (fun k => (A*Q (idx k)) (r j) (some l)) atTop
        (𝓝 (∑ i : Fin D,A (r j) i * z.1 i (some l))) := by
      simp only [Matrix.mul_apply]
      exact tends_sum Finset.univ _ _ (fun i _ => tendsto_const_nhds.mul (hqLim i (some l)))
    exact tendsto_nhds_unique ht' ht
  have hGram (l m : Fin d) :
      (fun i : Fin D => z.1 i (some l)) ⬝ᵥ (fun i : Fin D => z.1 i (some m)) =
        if l=m then 1 else 0 := by
    have hh : Tendsto (fun k => ∑ i : Fin D,Q (idx k) i (some l)*Q (idx k) i (some m)) atTop
        (𝓝 (∑ i : Fin D,z.1 i (some l)*z.1 i (some m))) :=
      tends_sum Finset.univ _ _ (fun i _ => (hqLim i (some l)).mul (hqLim i (some m)))
    have hh' (k : ℕ) : (∑ i : Fin D,Q (idx k) i (some l)*Q (idx k) i (some m)) =
        if l=m then 1 else 0 := by
      have h := congrFun (congrFun (hQ (idx k)) (some l)) (some m)
      simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h
    have hh'' : Tendsto (fun k => ∑ i : Fin D,Q (idx k) i (some l)*Q (idx k) i (some m)) atTop
        (𝓝 (if l=m then 1 else 0)) := tendsto_const_nhds.congr (fun k => (hh' k).symm)
    exact tendsto_nhds_unique hh hh''
  let A' : Matrix (Vertex d) (Fin D) ℝ := fun j i => A (r j) i
  let V (j : Vertex d) := X (idx 0) j-z.2
  let U (l : Fin d) : Fin D→ℝ := fun i => z.1 i (some l)
  have hV (i j : Vertex d) : (A'*ᵥV j) i = -slack A b (X (idx 0) j) (r i) := by
    have h := sub_eq_zero.mp (Hcenter i)
    change b (r i) = (A*ᵥz.2) (r i) at h
    change (A*ᵥ(X (idx 0) j-z.2)) (r i) = _
    rw [Matrix.mulVec_sub,Pi.sub_apply,←h]
    unfold slack
    ring
  have hU (j : Vertex d) (l : Fin d) : (A'*ᵥU l) j=0 := Hthick j l
  have hind := independent_blocks A' V U
    (fun j => by rw [hV]; exact neg_ne_zero.mpr (ne_of_gt (hp' 0 j)))
    (fun i j h => by rw [hV,hz' 0 i j h,neg_zero])
    hU hGram
  have hc := hind.fintype_card_le_finrank
  simp only [Vertex,Coord,Fintype.card_sum,Fintype.card_option,Module.finrank_pi,
    Fintype.card_fin] at hc
  omega

end
end KleeSimilarity
