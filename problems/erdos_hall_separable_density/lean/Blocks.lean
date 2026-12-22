module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace ErdosHall
noncomputable section
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
def eventProb (E : Finset Ω) : ℝ := (E.card : ℝ) / Fintype.card Ω
def expect (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω
def ind (E : Finset Ω) (x : Ω) : ℝ := if x ∈ E then 1 else 0
omit [DecidableEq Ω] in
theorem expect_const (c : ℝ) : expect (Ω := Ω) (fun _ => c) = c := by
  simp [expect, Fintype.card_ne_zero]
omit [DecidableEq Ω] [Nonempty Ω] in
theorem expect_add (f g : Ω → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp [expect, Finset.sum_add_distrib, add_div]
omit [DecidableEq Ω] [Nonempty Ω] in
theorem expect_sub (f g : Ω → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp [expect, Finset.sum_sub_distrib, sub_div]
omit [DecidableEq Ω] [Nonempty Ω] in
theorem expect_mul (c : ℝ) (f : Ω → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  rw [expect, expect, ← Finset.mul_sum, mul_div_assoc]
omit [DecidableEq Ω] [Nonempty Ω] in
theorem expect_sum {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) :
    expect (fun x => ∑ i, f i x) = ∑ i, expect (f i) := by
  simp only [expect, ← Finset.sum_div]
  rw [Finset.sum_comm]
omit [DecidableEq Ω] in
theorem expect_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : expect f ≤ expect g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)
omit [Fintype Ω] [Nonempty Ω] in
theorem ind_nonneg (E : Finset Ω) (x : Ω) : 0 ≤ ind E x := by
  simp [ind]; split <;> norm_num
omit [Nonempty Ω] in
theorem expect_ind (E : Finset Ω) : expect (ind E) = eventProb E := by
  simp [expect, ind, eventProb]
omit [Fintype Ω] [Nonempty Ω] in
theorem ind_sq (E : Finset Ω) (x : Ω) : ind E x ^ 2 = ind E x := by
  unfold ind; split <;> norm_num
omit [Fintype Ω] [Nonempty Ω] in
theorem ind_mul (E F : Finset Ω) (x : Ω) :
    ind E x * ind F x = ind (E ∩ F) x := by
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;> simp [ind,he,hf]
omit [DecidableEq Ω] [Nonempty Ω] in
theorem eventProb_nonneg (E : Finset Ω) : 0 ≤ eventProb E := by unfold eventProb; positivity
theorem expect_markov (E : Finset Ω) (f : Ω → ℝ) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (_hc : 0 ≤ c) (h : ∀ x ∈ E, c ≤ f x) :
    c * eventProb E ≤ expect f := by
  rw [← expect_ind, ← expect_mul]
  apply expect_mono
  intro x
  by_cases hx : x ∈ E
  · simpa [ind,hx] using h x hx
  · simpa [ind,hx] using hf x
theorem eventProb_union_le (E F : Finset Ω) :
    eventProb (E ∪ F) ≤ eventProb E + eventProb F := by
  unfold eventProb
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le E F) (by positivity)
theorem eventProb_compl (E : Finset Ω) : eventProb (Finset.univ \ E) = 1 - eventProb E := by
  unfold eventProb
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ,
    Nat.cast_sub (Finset.card_le_univ E), sub_div, div_self (by positivity)]
omit [DecidableEq Ω] in
theorem eventProb_mono {E F : Finset Ω} (h : E ⊆ F) : eventProb E ≤ eventProb F := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)
theorem centered_pair (E F : Finset Ω) :
    expect (fun x => (ind E x - eventProb E) * (ind F x - eventProb F)) =
      eventProb (E ∩ F) - eventProb E * eventProb F := by
  have he : (fun x => (ind E x - eventProb E) * (ind F x - eventProb F)) =
    (fun x => (ind (E ∩ F) x - eventProb F * ind E x) - eventProb E * ind F x +
      eventProb E * eventProb F) := by
    funext x
    rw [← ind_mul]
    ring
  rw [he, expect_add, expect_sub, expect_sub, expect_mul, expect_mul,
    expect_const, expect_ind, expect_ind, expect_ind]
  ring
theorem variance_bound {k : ℕ} (E : Fin k → Finset Ω)
    (hind : ∀ i j, i ≠ j → eventProb (E i ∩ E j) = eventProb (E i) * eventProb (E j)) :
    expect (fun x => ((∑ i, ind (E i) x) - ∑ i, eventProb (E i)) ^ 2) ≤
      ∑ i, eventProb (E i) := by
  classical
  have he : (fun x => ((∑ i, ind (E i) x) - ∑ i, eventProb (E i)) ^ 2) =
      fun x => ∑ i, ∑ j, (ind (E i) x - eventProb (E i)) *
        (ind (E j) x - eventProb (E j)) := by
    funext x
    rw [← Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [he, expect_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [expect_sum]
  have h : ∑ j : Fin k, expect (fun x =>
      (ind (E i) x - eventProb (E i)) * (ind (E j) x - eventProb (E j))) =
      eventProb (E i) - eventProb (E i)^2 := by
    rw [Finset.sum_eq_single i]
    · simp [centered_pair, pow_two]
    · intro j _ hj
      rw [centered_pair, hind i j (Ne.symm hj), sub_self]
    · simp
  rw [h]
  linarith [sq_nonneg (eventProb (E i))]
theorem good_success_probability {k : ℕ} (E B : Fin k → Finset Ω) (ε : ℝ)
    (hε : 0 < ε)
    (hind : ∀ i j, i ≠ j → eventProb (E i ∩ E j) = eventProb (E i) * eventProb (E j))
    (hbad : ∀ i, eventProb (E i ∩ B i) ≤ ε * eventProb (E i))
    (hμ : 4 < ε * ∑ i, eventProb (E i)) :
    1 - 3 * ε ≤ eventProb (Finset.univ.biUnion (fun i => E i \ B i)) := by
  classical
  let μ : ℝ := ∑ i, eventProb (E i)
  let S : Ω → ℝ := fun x => ∑ i, ind (E i) x
  let T : Ω → ℝ := fun x => ∑ i, ind (E i ∩ B i) x
  let A : Finset Ω := Finset.univ.filter (fun x => S x < μ / 2)
  let D : Finset Ω := Finset.univ.filter (fun x => μ / 2 ≤ T x)
  let G : Finset Ω := Finset.univ.biUnion (fun i => E i \ B i)
  change 4 < ε * μ at hμ
  have hμpos : 0 < μ := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  have hA : (μ/2)^2 * eventProb A ≤ μ := by
    apply le_trans (expect_markov A (fun x => (S x - μ)^2) ((μ/2)^2)
      (fun x => sq_nonneg _) (sq_nonneg _) ?_) (variance_bound E hind)
    intro x hx
    have hh : S x < μ/2 := (Finset.mem_filter.mp hx).2
    nlinarith [sq_nonneg (S x - μ/2), mul_nonpos_of_nonneg_of_nonpos hμpos.le (show S x - μ/2 ≤ 0 by linarith)]
  have hA' : eventProb A ≤ ε := by
    by_contra! hh
    have hprod := mul_pos hμpos (sub_pos.mpr hh)
    have hpos := mul_pos hμpos (show 0 < ε * μ - 4 by linarith)
    nlinarith [mul_pos hμpos hprod]
  have hD : (μ/2) * eventProb D ≤ ε * μ := by
    apply le_trans (expect_markov D T (μ/2) (fun x => Finset.sum_nonneg fun i _ => ind_nonneg _ _) (by positivity) ?_)
    · dsimp [T]
      rw [expect_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [expect_ind]; exact hbad i
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  have hD' : eventProb D ≤ 2*ε := by
    by_contra! hh
    nlinarith [mul_pos hμpos (sub_pos.mpr hh)]
  have hsub : Finset.univ \ G ⊆ A ∪ D := by
    intro x hx
    have hxG : x ∉ G := (Finset.mem_sdiff.mp hx).2
    have heq : S x = T x := by
      apply Finset.sum_congr rfl
      intro i _
      have h : x ∈ E i → x ∈ B i := by
        intro he
        by_contra hn
        apply hxG
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨he, hn⟩⟩
      by_cases he : x ∈ E i
      · simp [ind, he, h he]
      · simp [ind, he]
    by_cases h : S x < μ/2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
  have hh := (eventProb_mono hsub).trans (eventProb_union_le A D)
  rw [eventProb_compl] at hh
  change 1-3*ε ≤ eventProb G
  linarith
end
end ErdosHall

namespace ErdosHall
noncomputable section
theorem cylinder_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    (S : Finset ι) (E F : Finset (∀ i, X i))
    (hE : ∀ x y, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E))
    (hF : ∀ x y, (∀ i ∉ S, x i = y i) → (x ∈ F ↔ y ∈ F)) :
    eventProb (E ∩ F) = eventProb E * eventProb F := by
  classical
  let L := ∀ i : {i // i ∈ S}, X i
  let R := ∀ i : {i // i ∉ S}, X i
  let e : (∀ i, X i) ≃ L × R := Equiv.piEquivPiSubtypeProd (· ∈ S) X
  let l0 : L := Classical.choice inferInstance
  let r0 : R := Classical.choice inferInstance
  let A : Finset L := Finset.univ.filter (fun l => e.symm (l,r0) ∈ E)
  let B : Finset R := Finset.univ.filter (fun r => e.symm (l0,r) ∈ F)
  have he (z : L × R) : e.symm z ∈ E ↔ z.1 ∈ A := by
    rw [show z.1 ∈ A ↔ e.symm (z.1,r0) ∈ E by simp [A]]
    apply hE
    intro i hi
    have h1 := congrArg (fun w : L × R => w.1 ⟨i,hi⟩) (e.apply_symm_apply z)
    have h2 := congrArg (fun w : L × R => w.1 ⟨i,hi⟩) (e.apply_symm_apply (z.1,r0))
    change e.symm z i = z.1 ⟨i,hi⟩ at h1
    change e.symm (z.1,r0) i = z.1 ⟨i,hi⟩ at h2
    exact h1.trans h2.symm
  have hf (z : L × R) : e.symm z ∈ F ↔ z.2 ∈ B := by
    rw [show z.2 ∈ B ↔ e.symm (l0,z.2) ∈ F by simp [B]]
    apply hF
    intro i hi
    have h1 := congrArg (fun w : L × R => w.2 ⟨i,hi⟩) (e.apply_symm_apply z)
    have h2 := congrArg (fun w : L × R => w.2 ⟨i,hi⟩) (e.apply_symm_apply (l0,z.2))
    change e.symm z i = z.2 ⟨i,hi⟩ at h1
    change e.symm (l0,z.2) i = z.2 ⟨i,hi⟩ at h2
    exact h1.trans h2.symm
  have hmap (C : Finset (∀ i, X i)) (z : L × R) :
      z ∈ C.map e.toEmbedding ↔ e.symm z ∈ C := by
    constructor
    · intro hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_map.mp hz
      have hh : e x = z := hxz
      rwa [← hh, e.symm_apply_apply]
    · intro hz
      exact Finset.mem_map.mpr ⟨e.symm z,hz,e.apply_symm_apply z⟩
  have h1 : E.map e.toEmbedding = A ×ˢ (Finset.univ : Finset R) := by
    ext z; rw [hmap, he]; simp
  have h2 : F.map e.toEmbedding = (Finset.univ : Finset L) ×ˢ B := by
    ext z; rw [hmap, hf]; simp
  have h3 : (E ∩ F).map e.toEmbedding = A ×ˢ B := by
    ext z; rw [hmap, Finset.mem_inter, he, hf, Finset.mem_product]
  have hc1 := congrArg Finset.card h1
  have hc2 := congrArg Finset.card h2
  have hc3 := congrArg Finset.card h3
  simp only [Finset.card_map, Finset.card_product, Finset.card_univ] at hc1 hc2 hc3
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  unfold eventProb
  rw [hc1,hc2,hc3,hc]
  push_cast
  have hL : (Fintype.card L : ℝ) ≠ 0 := by positivity
  have hR : (Fintype.card R : ℝ) ≠ 0 := by positivity
  generalize ha : (A.card : ℝ) = a
  generalize hb : (B.card : ℝ) = b
  generalize hl : (Fintype.card L : ℝ) = l at *
  generalize hr : (Fintype.card R : ℝ) = r at *
  field_simp [hL,hR]
end
end ErdosHall

namespace ErdosHall
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
def box (C : ∀ i, Finset (X i)) : Finset (∀ i, X i) :=
  Finset.univ.filter (fun x => ∀ i, x i ∈ C i)
omit [∀ i, Nonempty (X i)] in
theorem box_card (C : ∀ i, Finset (X i)) :
    (box X C).card = ∏ i, (C i).card := by
  classical
  let e : (box X C) ≃ (∀ i, C i) :=
    { toFun := fun x i => ⟨x.val i, (Finset.mem_filter.mp x.property).2 i⟩
      invFun := fun x => ⟨fun i => (x i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (x i).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_congr e
omit [∀ i, Nonempty (X i)] in
theorem box_probability (C : ∀ i, Finset (X i)) :
    eventProb (box X C) = ∏ i, eventProb (C i) := by
  classical
  unfold eventProb
  rw [box_card, Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]
def selectedBox (zero one : ∀ i, Finset (X i)) (j : ι) :=
  box X (fun i => if i = j then one i else zero i)
omit [∀ i, Nonempty (X i)] in
theorem selectedBox_probability (zero one : ∀ i, Finset (X i)) (p : ι → ℝ)
    (h : ∀ i, eventProb (one i) = eventProb (zero i) / p i) (j : ι) :
    eventProb (selectedBox X zero one j) =
      (∏ i, eventProb (zero i)) / p j := by
  classical
  rw [selectedBox, box_probability]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true, h]
  rw [← div_mul_eq_mul_div]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]
omit [∀ i, Nonempty (X i)] in
theorem selectedBox_disjoint (zero one : ∀ i, Finset (X i))
    (h : ∀ i, Disjoint (zero i) (one i)) {j k : ι} (hjk : j ≠ k) :
    Disjoint (selectedBox X zero one j) (selectedBox X zero one k) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxj := (Finset.mem_filter.mp hx).2 j
  have hyj := (Finset.mem_filter.mp hy).2 j
  have hxj' : x j ∈ one j := by simpa using hxj
  have hyj' : x j ∈ zero j := by simpa [hjk] using hyj
  exact Finset.disjoint_left.mp (h j) hyj' hxj'
omit [∀ i, Nonempty (X i)] in
theorem single_one_probability (zero one : ∀ i, Finset (X i)) (p : ι → ℝ)
    (h : ∀ i, eventProb (one i) = eventProb (zero i) / p i)
    (hd : ∀ i, Disjoint (zero i) (one i)) (J : Finset ι) :
    eventProb (J.biUnion (selectedBox X zero one)) =
      (∏ i, eventProb (zero i)) * ∑ j ∈ J, (p j)⁻¹ := by
  classical
  calc
    eventProb (J.biUnion (selectedBox X zero one)) = ∑ j ∈ J, eventProb (selectedBox X zero one j) := by
      unfold eventProb
      rw [Finset.card_biUnion (fun j _ k _ hjk => selectedBox_disjoint X zero one hd hjk)]
      push_cast
      rw [Finset.sum_div]
    _ = _ := by simp only [selectedBox_probability X zero one p h, div_eq_mul_inv, Finset.mul_sum]
end
end ErdosHall

namespace ErdosHall
open Filter in
theorem block_lower_of_limits (a b : ℕ → ℝ) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (ha : Tendsto a atTop (nhds A)) (hb : Tendsto b atTop (nhds B)) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N, γ ≤ a n * b n := by
  refine ⟨A*B/2, by positivity, ?_⟩
  have h := ha.mul hb
  have hev : ∀ᶠ n in atTop, A*B/2 < a n*b n := h.eventually_const_lt (by nlinarith [mul_pos hA hB])
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun n hn => (hN n hn).le⟩
end ErdosHall

