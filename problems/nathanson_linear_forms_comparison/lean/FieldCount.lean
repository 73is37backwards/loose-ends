module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
open scoped BigOperators
variable {K V R : Type*} [Field K] [Fintype K] [Fintype V] [Fintype R]

/-- Affine solutions of the specified row equations. -/
def affineSolutions (A : R → V → K) (b : R → K) : Finset (V → K) := by
  classical
  exact univ.filter fun x => ∀ r, ∑ v, A r v * x v = b r

@[simp] theorem mem_affineSolutions (A : R → V → K) (b : R → K) (x : V → K) :
    x ∈ affineSolutions A b ↔ ∀ r, ∑ v, A r v * x v = b r := by
  classical
  simp [affineSolutions]

/-- An affine solution fiber is either empty or injects into the annihilator of the row span. -/
theorem affine_count (A : R → V → K) (b : R → K) :
    (affineSolutions A b).card ≤ (Fintype.card K) ^
      (Fintype.card V - Module.finrank K (Submodule.span K (Set.range A))) := by
  classical
  let E := dotProductEquiv K V
  let W := (Submodule.span K (Set.range A)).map E.toLinearMap
  have hW : Module.finrank K W = Module.finrank K (Submodule.span K (Set.range A)) :=
    LinearEquiv.finrank_map_eq E _
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW, Module.finrank_fintype_fun_eq_card] at hdim
  have hdim' : Module.finrank K W.dualCoannihilator =
      Fintype.card V - Module.finrank K (Submodule.span K (Set.range A)) := by omega
  by_cases hn : (affineSolutions A b).Nonempty
  · obtain ⟨x₀,h₀⟩ := hn
    let inj : ↥(affineSolutions A b) → W.dualCoannihilator := fun x =>
      ⟨x.val - x₀, by
        rw [Submodule.mem_dualCoannihilator]
        intro f hf
        obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hf
        have hx := (mem_affineSolutions A b x.val).mp x.property
        have hx₀ := (mem_affineSolutions A b x₀).mp h₀
        clear hf
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨r,rfl⟩ := hv
          change (∑ i, A r i * (x.val i - x₀ i)) = 0
          simp only [mul_sub, sum_sub_distrib,hx r,hx₀ r,sub_self]
        | zero => simp [E]
        | add v w _ _ hv hw => simp only [LinearEquiv.coe_coe, map_add, LinearMap.add_apply] at *; rw [hv,hw,add_zero]
        | smul c v _ hv => simp only [LinearEquiv.coe_coe,map_smul,LinearMap.smul_apply] at *; rw [hv,smul_zero]⟩
    have hinj : Injective inj := by
      intro x y he
      apply Subtype.ext
      have he' : x.val-x₀=y.val-x₀ := congrArg Subtype.val he
      exact sub_left_inj.mp he'
    have hc := Fintype.card_le_of_injective inj hinj
    rw [Module.card_eq_pow_finrank (K:=K) (V:=W.dualCoannihilator), hdim'] at hc
    simpa only [Fintype.card_coe] using hc
  · have hzero : (affineSolutions A b).card = 0 := by
      simpa [Finset.nonempty_iff_ne_empty] using hn
    simp [hzero]

/-- A nonempty affine fiber has exactly the cardinality of its homogeneous fiber. -/
theorem affine_count_of_nonempty (A : R → V → K) (b : R → K)
    (hn : (affineSolutions A b).Nonempty) :
    (affineSolutions A b).card = (Fintype.card K) ^
      (Fintype.card V - Module.finrank K (Submodule.span K (Set.range A))) := by
  classical
  apply le_antisymm (affine_count A b)
  let E := dotProductEquiv K V
  let W := (Submodule.span K (Set.range A)).map E.toLinearMap
  have hW : Module.finrank K W = Module.finrank K (Submodule.span K (Set.range A)) :=
    LinearEquiv.finrank_map_eq E _
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW, Module.finrank_fintype_fun_eq_card] at hdim
  have hdim' : Module.finrank K W.dualCoannihilator =
      Fintype.card V - Module.finrank K (Submodule.span K (Set.range A)) := by omega
  obtain ⟨x₀,h₀⟩ := hn
  let inj : W.dualCoannihilator → ↥(affineSolutions A b) := fun x =>
    ⟨x.val + x₀, by
      rw [mem_affineSolutions]
      intro r
      have hx := (Submodule.mem_dualCoannihilator _).mp x.property (E (A r))
        (Submodule.mem_map.mpr ⟨A r, Submodule.subset_span ⟨r,rfl⟩, rfl⟩)
      change (∑ v, A r v * x.val v) = 0 at hx
      have hy := (mem_affineSolutions A b x₀).mp h₀ r
      simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, zero_add]⟩
  have hi : Injective inj := by
    intro x y he
    apply Subtype.ext
    have he' : x.val+x₀=y.val+x₀ := congrArg Subtype.val he
    exact add_right_cancel he'
  have hc := Fintype.card_le_of_injective inj hi
  rw [Module.card_eq_pow_finrank (K:=K) (V:=W.dualCoannihilator), hdim'] at hc
  simpa only [Fintype.card_coe] using hc

/-- The nonzero single equation always has a solution. -/
theorem single_count (f : V → K) (i : V) (b : K) (hi : f i ≠ 0) :
    (affineSolutions (fun _ : Unit => f) (fun _ => b)).card =
      (Fintype.card K) ^ (Fintype.card V - 1) := by
  classical
  have hn : (affineSolutions (fun _ : Unit => f) (fun _ => b)).Nonempty := by
    refine ⟨fun j => if j=i then b / f i else 0, ?_⟩
    rw [mem_affineSolutions]
    intro r
    simp only [mul_ite, mul_zero]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    field_simp
  have he := affine_count_of_nonempty (fun _ : Unit => f) (fun _ => b) hn
  have hr : Set.range (fun _ : Unit => f) = {f} := by ext x; simp
  rw [hr, finrank_span_singleton (by intro h; exact hi (congrFun h i))] at he
  exact he


/-- Nonzero integer values with absolute value below the modulus survive reduction. -/
theorem intCast_survives (a : ℤ) (p : ℕ) (ha : a ≠ 0) (hp : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
  have hle := Int.natAbs_le_of_dvd_ne_zero hd ha
  simp at hle
  omega

/-- Cross determinants exclude all proportionalities, even after permutations,
for every sufficiently large modulus. -/
theorem casts_nonproportional (h : ℕ) (u w : Fin h → ℤ)
    (hn : ∀ e : Fin h ≃ Fin h, ∃ i j,
      u (e i) * w j - u (e j) * w i ≠ 0) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ e : Fin h ≃ Fin h, ∀ c : ZMod p,
      ¬ (∀ i, (w i : ZMod p) = c * (u (e i) : ZMod p)) := by
  classical
  let B := (univ : Finset ((Fin h ≃ Fin h) × Fin h × Fin h)).sup
    (fun z => (u (z.1 z.2.1) * w z.2.2 - u (z.1 z.2.2) * w z.2.1).natAbs)
  refine ⟨B, ?_⟩
  intro p hp e c he
  obtain ⟨i,j,hij⟩ := hn e
  have hlt : (u (e i) * w j - u (e j) * w i).natAbs < p :=
    lt_of_le_of_lt (Finset.le_sup (f:=fun z : (Fin h ≃ Fin h) × Fin h × Fin h =>
      (u (z.1 z.2.1) * w z.2.2 - u (z.1 z.2.2) * w z.2.1).natAbs)
      (Finset.mem_univ (e,i,j))) hp
  apply intCast_survives _ _ hij hlt
  push_cast
  rw [he i, he j]
  ring


omit [Fintype K] [Fintype V] in
/-- Two rows with a nonzero 2 by 2 minor have rank two. -/
theorem pair_independent (f g : V → K) (i j : V)
    (hd : f i * g j - f j * g i ≠ 0) :
    LinearIndependent K (![f,g] : Fin 2 → V → K) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hi := congrFun hc i
  have hj := congrFun hc j
  simp [Fin.sum_univ_two] at hi hj
  have h0 : c 0 * (f i * g j - f j * g i) = 0 := by
    linear_combination g j * hi - g i * hj
  have h1 : c 1 * (f i * g j - f j * g i) = 0 := by
    linear_combination f i * hj - f j * hi
  fin_cases k
  · exact (mul_eq_zero.mp h0).resolve_right hd
  · exact (mul_eq_zero.mp h1).resolve_right hd

/-- The overlap count for nonproportional row pairs. -/
theorem pair_count (f g : V → K) (i j : V) (b : Fin 2 → K)
    (hd : f i * g j - f j * g i ≠ 0) :
    (affineSolutions (![f,g] : Fin 2 → V → K) b).card ≤
      (Fintype.card K) ^ (Fintype.card V - 2) := by
  have hh := affine_count (![f,g] : Fin 2 → V → K) b
  rw [finrank_span_eq_card (pair_independent f g i j hd), Fintype.card_fin] at hh
  exact hh

/-- If one row has a fresh coordinate and the other is nonzero, the two rows
have a nonzero minor. This handles partially overlapping supports. -/
theorem pair_count_fresh (f g : V → K) (i j : V) (b : Fin 2 → K)
    (hi : f i ≠ 0) (hgi : g i = 0) (hj : g j ≠ 0) :
    (affineSolutions (![f,g] : Fin 2 → V → K) b).card ≤
      (Fintype.card K) ^ (Fintype.card V - 2) := by
  apply pair_count f g i j b
  simp [hgi, mul_ne_zero hi hj]


local instance fieldCountClassicalDecEq : DecidableEq K := Classical.decEq K
attribute [local instance] Classical.propDecidable

/-- The diagonal equation uses only two coordinates, so it is independent of
any full-support row when there is a third coordinate. -/
theorem collision_count {h : ℕ} (hh : 3 ≤ h) (f : Fin h → K)
    (hf : ∀ i, f i ≠ 0) (b : K) (i j : Fin h) (hij : i ≠ j) :
    ((affineSolutions (fun _ : Unit => f) (fun _ => b)).filter
      (fun x => x i = x j)).card ≤ Fintype.card K ^ (h-2) := by
  classical
  let g : Fin h → K := fun k => (if k=i then 1 else 0) - (if k=j then 1 else 0)
  have he : ∃ k : Fin h, k ≠ i ∧ k ≠ j := by
    by_contra! hne
    have H : (univ : Finset (Fin h)) ⊆ {i,j} := by
      intro k hk; simp; by_cases hki : k=i
      · exact Or.inl hki
      · exact Or.inr (hne k hki)
    have hc := card_le_card H
    simp [hij] at hc
    omega
  obtain ⟨k,hki,hkj⟩ := he
  have hgk : g k = 0 := by simp [g,hki,hkj]
  have hgi : g i ≠ 0 := by simp [g,hij]
  have hc := pair_count_fresh f g k i ![b,0] (hf k) hgk hgi
  rw [Fintype.card_fin] at hc
  refine le_trans (card_le_card ?_) hc
  intro x hx
  obtain ⟨hfx,hxij⟩ := mem_filter.mp hx
  rw [mem_affineSolutions]
  intro t
  fin_cases t
  · simpa using (mem_affineSolutions _ _ _).mp hfx ()
  · change (∑ k, g k * x k) = 0
    simp only [g, sub_mul, sum_sub_distrib, ite_mul, one_mul,zero_mul]
    simp [hxij]

/-- Fixing one coordinate also costs at most p^(h-2) solutions. -/
theorem fixed_coordinate_count {h : ℕ} (hh : 2 ≤ h) (f : Fin h → K)
    (hf : ∀ i, f i ≠ 0) (b a : K) (i : Fin h) :
    ((affineSolutions (fun _ : Unit => f) (fun _ => b)).filter
      (fun x => x i = a)).card ≤ Fintype.card K ^ (h-2) := by
  classical
  let g : Fin h → K := fun k => if k=i then 1 else 0
  have he : ∃ k : Fin h, k ≠ i := by
    by_contra! hne
    have H : (univ : Finset (Fin h)) ⊆ {i} := by intro k hk; simp [hne k]
    have hc := card_le_card H
    simp at hc
    omega
  obtain ⟨k,hki⟩ := he
  have hgk : g k = 0 := by simp [g,hki]
  have hgi : g i ≠ 0 := by simp [g]
  have hc := pair_count_fresh f g k i ![b,a] (hf k) hgk hgi
  rw [Fintype.card_fin] at hc
  refine le_trans (card_le_card ?_) hc
  intro x hx
  obtain ⟨hfx,hxi⟩ := mem_filter.mp hx
  rw [mem_affineSolutions]
  intro t
  fin_cases t
  · simpa using (mem_affineSolutions _ _ _).mp hfx ()
  · change (∑ k, g k * x k) = a
    simp [g,ite_mul,hxi]


/-- A union bound on collisions and forbidden vertices. A coarse h² bound
rather than binomial(h,2) suffices for the uniform asymptotic estimate. -/
theorem distinct_avoiding_count {h : ℕ} (hh : 3 ≤ h) (f : Fin h → K)
    (hf : ∀ i, f i ≠ 0) (b : K) (U : Finset K) :
    Fintype.card K ^ (h-1) - (h*h + h*U.card) * Fintype.card K ^ (h-2) ≤
      ((affineSolutions (fun _ : Unit => f) (fun _ => b)).filter
        (fun x => Function.Injective x ∧ ∀ i, x i ∉ U)).card := by
  classical
  let S := affineSolutions (fun _ : Unit => f) (fun _ => b)
  let P := (univ : Finset (Fin h × Fin h)).filter (fun ij => ij.1 ≠ ij.2)
  let Q : Finset (Fin h × K) := univ ×ˢ U
  let C := P.biUnion (fun ij => S.filter (fun x => x ij.1 = x ij.2))
  let D := Q.biUnion (fun ia => S.filter (fun x => x ia.1 = ia.2))
  let G := S.filter (fun x => Function.Injective x ∧ ∀ i, x i ∉ U)
  have hS : S.card = Fintype.card K ^ (h-1) := by
    have H := single_count f ⟨0,by omega⟩ b (hf ⟨0,by omega⟩)
    simpa [S] using H
  have hP : P.card ≤ h*h := by
    have H := card_filter_le (univ : Finset (Fin h × Fin h)) (fun ij => ij.1 ≠ ij.2)
    simpa [P,Fintype.card_prod] using H
  have hQ : Q.card = h*U.card := by simp [Q]
  have hC : C.card ≤ P.card * Fintype.card K ^ (h-2) := by
    apply card_biUnion_le_card_mul
    intro ij hij
    exact collision_count hh f hf b ij.1 ij.2 ((mem_filter.mp hij).2)
  have hD : D.card ≤ Q.card * Fintype.card K ^ (h-2) := by
    apply card_biUnion_le_card_mul
    intro ia hia
    exact fixed_coordinate_count (by omega) f hf b ia.2 ia.1
  have hsub : S ⊆ G ∪ (C ∪ D) := by
    intro x hx
    by_cases h : Injective x ∧ ∀ i,x i ∉ U
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · apply mem_union_right
      by_cases hi : Injective x
      · apply mem_union_right
        obtain ⟨i,hiU⟩ : ∃ i,x i ∈ U := by simpa [hi] using h
        apply mem_biUnion.mpr
        exact ⟨(i,x i), by simp [Q,hiU], mem_filter.mpr ⟨hx,rfl⟩⟩
      · apply mem_union_left
        obtain ⟨i,j,hij,he⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
          simpa [Injective] using hi
        apply mem_biUnion.mpr
        exact ⟨(i,j), by simp [P,he], mem_filter.mpr ⟨hx,hij⟩⟩
  have hle : S.card ≤ G.card + (C.card+D.card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have hC' := hC.trans (Nat.mul_le_mul_right _ hP)
  rw [hQ] at hD
  rw [hS] at hle
  rw [add_mul]
  change _ ≤ G.card
  omega


/-- Rational nonproportionality provides a nonzero cross determinant for every permutation. -/
theorem cross_determinants_of_rat (h : ℕ) (hh : 0<h) (u w : Fin h → ℤ)
    (hu : ∀ i,u i ≠ 0)
    (hprop : ∀ e : Fin h ≃ Fin h, ∀ c : ℚ,
      ¬ (∀ i, (w i : ℚ) = c * (u (e i) : ℚ))) :
    ∀ e : Fin h ≃ Fin h, ∃ i j,
      u (e i) * w j - u (e j) * w i ≠ 0 := by
  intro e
  by_contra! hdet
  let i₀ : Fin h := ⟨0,hh⟩
  apply hprop e ((w i₀ : ℚ)/(u (e i₀) : ℚ))
  intro j
  have hz : (u (e i₀) : ℚ)*(w j : ℚ)-(u (e j) : ℚ)*(w i₀ : ℚ)=0 := by
    exact_mod_cast hdet i₀ j
  have hn : (u (e i₀) : ℚ) ≠ 0 := by exact_mod_cast hu (e i₀)
  field_simp
  linear_combination hz

/-- Coefficients and all permutation cross determinants survive every large modulus. -/
theorem good_moduli (h : ℕ) (hh : 0<h) (u w : Fin h → ℤ)
    (hu : ∀ i,u i ≠ 0) (hw : ∀ i,w i ≠ 0)
    (hprop : ∀ e : Fin h ≃ Fin h, ∀ c : ℚ,
      ¬ (∀ i, (w i : ℚ) = c * (u (e i) : ℚ))) :
    ∃ B : ℕ, ∀ p : ℕ, B<p →
      (∀ i,(u i : ZMod p)≠0) ∧ (∀ i,(w i : ZMod p)≠0) ∧
      (∀ e : Fin h ≃ Fin h, ∀ c : ZMod p,
        ¬ (∀ i,(w i : ZMod p)=c*(u (e i) : ZMod p))) := by
  classical
  obtain ⟨B,hB⟩ := casts_nonproportional h u w (cross_determinants_of_rat h hh u w hu hprop)
  let U := (univ : Finset (Fin h)).sup (fun i => (u i).natAbs)
  let W := (univ : Finset (Fin h)).sup (fun i => (w i).natAbs)
  refine ⟨max B (max U W), ?_⟩
  intro p hp
  have hBp : B<p := lt_of_le_of_lt (le_max_left _ _) hp
  have hUp : U<p := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hWp : W<p := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  exact ⟨fun i => intCast_survives (u i) p (hu i) (lt_of_le_of_lt (Finset.le_sup (f:=fun i => (u i).natAbs) (mem_univ i)) hUp),
    fun i => intCast_survives (w i) p (hw i) (lt_of_le_of_lt (Finset.le_sup (f:=fun i => (w i).natAbs) (mem_univ i)) hWp), hB p hBp⟩


omit [Field K] [Fintype K] in
/-- Ordering distinct vertices gives at most h! tuples per unordered edge. -/
theorem ordered_to_edges {h : ℕ} (T : Finset (Fin h → K))
    (hT : ∀ x∈T, Injective x) :
    T.card ≤ h.factorial * (T.image (fun x => (univ : Finset (Fin h)).image x)).card := by
  classical
  let E : (Fin h → K) → Finset K := fun x => univ.image x
  change T.card ≤ h.factorial * (T.image E).card
  apply card_le_mul_card_image
  intro b hb
  let F := T.filter (fun x => E x=b)
  have he : ∀ x : ↥F, ∀ i, x.val i ∈ b := by
    intro x i
    rw [← (mem_filter.mp x.property).2]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let φ : ↥F → (Fin h ≃ ↥b) := fun x => Equiv.ofBijective (fun i => ⟨x.val i,he x i⟩)
    ⟨fun i j e => hT x.val (mem_filter.mp x.property).1 (congrArg Subtype.val e), by
      intro y
      have hy : y.val ∈ E x.val := by rw [(mem_filter.mp x.property).2]; exact y.property
      obtain ⟨i,_,hi⟩ := mem_image.mp hy
      exact ⟨i,Subtype.ext hi⟩⟩
  have hφ : Injective φ := by
    intro x y heq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrArg (fun e : Fin h ≃ ↥b => e i) heq)
  obtain ⟨x,hx,hxb⟩ := mem_image.mp hb
  let x' : ↥F := ⟨x,mem_filter.mpr ⟨hx,hxb⟩⟩
  have hcard := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_equiv (φ x'),Fintype.card_fin,Fintype.card_coe] at hcard
  exact hcard


/-- Uniform h-edge lower bound after removing forbidden vertices. -/
theorem edge_lower_bound {h : ℕ} (hh : 3 ≤ h) (f : Fin h → K)
    (hf : ∀ i, f i ≠ 0) (b : K) (U : Finset K) :
    Fintype.card K ^ (h-1) - (h*h + h*U.card) * Fintype.card K ^ (h-2) ≤
      h.factorial * (((affineSolutions (fun _ : Unit => f) (fun _ => b)).filter
        (fun x => Function.Injective x ∧ ∀ i, x i ∉ U)).image
        (fun x => (univ : Finset (Fin h)).image x)).card := by
  refine (distinct_avoiding_count hh f hf b U).trans (ordered_to_edges _ ?_)
  intro x hx
  exact ((mem_filter.mp hx).2).1

#print axioms affine_count
#print axioms affine_count_of_nonempty
#print axioms single_count
#print axioms pair_count_fresh
#print axioms collision_count
#print axioms fixed_coordinate_count
#print axioms distinct_avoiding_count
#print axioms good_moduli
#print axioms ordered_to_edges
#print axioms edge_lower_bound


end
end NathansonComparison
