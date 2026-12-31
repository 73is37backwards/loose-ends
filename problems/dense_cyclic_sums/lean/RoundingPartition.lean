module

public import problems.dense_cyclic_sums.lean.RoundingWeights

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
  [AddCommGroup G]

/-- Cut a set of weighted edges without changing any surviving weight. -/
def keepWeight (w : Edge G C → ℝ) (P : Edge G C → Prop) : Edge G C → ℝ := by
  classical
  exact fun e => if P e then w e else 0

omit [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma keepWeight_nonneg {w : Edge G C → ℝ} (hw : ∀ e, 0 ≤ w e) (P : Edge G C → Prop) :
    ∀ e, 0 ≤ keepWeight w P e := by
  intro e
  unfold keepWeight
  split <;> simp [hw]

omit [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma keepWeight_le {w : Edge G C → ℝ} (hw : ∀ e, 0 ≤ w e) (P : Edge G C → Prop) :
    ∀ e, keepWeight w P e ≤ w e := by
  intro e
  unfold keepWeight
  split <;> simp [hw]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma mass_mono {w w' : Edge G C → ℝ} (hle : ∀ e, w' e ≤ w e) : mass w' ≤ mass w :=
  sum_le_sum (fun e _ => hle e)

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma load_mono {w w' : Edge G C → ℝ} (hle : ∀ e, w' e ≤ w e) (v : RoundingVertex G C) :
    load w' v ≤ load w v := by
  cases v with
  | inl x => exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => hle _))
  | inr a => cases a <;> exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => hle _))

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma load_add (w w' : Edge G C → ℝ) (v : RoundingVertex G C) :
    load (fun e => w e + w' e) v = load w v + load w' v := by
  cases v with
  | inl x => simp [load, loadX, sum_add_distrib]
  | inr a => cases a <;> simp [load, loadY, loadZ, sum_add_distrib]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma load_scale (w : Edge G C → ℝ) (r : ℝ) (v : RoundingVertex G C) :
    load (fun e => r * w e) v = r * load w v := by
  cases v with
  | inl x => simp [load, loadX, mul_sum]
  | inr a => cases a <;> simp [load, loadY, loadZ, mul_sum]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma mass_scale (w : Edge G C → ℝ) (r : ℝ) :
    mass (fun e => r * w e) = r * mass w := by simp [mass, mul_sum]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma mass_add (w w' : Edge G C → ℝ) :
    mass (fun e => w e + w' e) = mass w + mass w' := by simp [mass, sum_add_distrib]

omit [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma pairMass_mono {w w' : Edge G C → ℝ} (hle : ∀ e, w' e ≤ w e) (y z : G) :
    pairMass w' y z ≤ pairMass w y z := sum_le_sum (fun x _ => hle (x,y,z))

omit [Fintype G] [DecidableEq C] in
lemma pairMass_bound (I : DenseInstance G C) {w : Edge G C → ℝ} (b : ℝ)
    (hoff : ∀ e ∉ I.edges, w e = 0) (hb : ∀ e, w e ≤ b) (y z : G) :
    pairMass w y z ≤ (I.multiplicity (z-y):ℝ)*b := by
  classical
  let S := I.X.filter (fun x => I.label x = z-y)
  have heq : pairMass w y z = ∑ x ∈ S, w (x,y,z) := by
    unfold pairMass
    apply Eq.symm
    apply sum_subset (subset_univ S)
    intro x _ hx
    apply hoff
    intro he
    have hh := (I.mem_edges (x,y,z)).mp he
    apply hx
    exact mem_filter.mpr ⟨hh.1, by simpa only [eq_sub_iff_add_eq] using hh.2.2.2⟩
  rw [heq]
  calc
    _ ≤ ∑ _x ∈ S, b := sum_le_sum (fun x _ => hb (x,y,z))
    _ = _ := by simp [S, DenseInstance.multiplicity, nsmul_eq_mul]

omit [Fintype G] in
lemma pairMass_light_bound (I : DenseInstance G C) {w : Edge G C → ℝ} (b t : ℝ)
    (hb0 : 0 ≤ b) (ht : 0 ≤ t) (hoff : ∀ e ∉ I.edges, w e = 0)
    (hb : ∀ e, w e ≤ b)
    (hl : ∀ e, t < (I.multiplicity (I.label e.1):ℝ) → w e = 0) (y z : G) :
    pairMass w y z ≤ t*b := by
  by_cases h : (I.multiplicity (z-y):ℝ) ≤ t
  · exact (pairMass_bound I b hoff hb y z).trans (mul_le_mul_of_nonneg_right h hb0)
  · have hh : pairMass w y z = 0 := by
      unfold pairMass
      apply sum_eq_zero
      intro x _
      by_cases he : (x,y,z) ∈ I.edges
      · have heq : I.label x = z-y := eq_sub_iff_add_eq.mpr ((I.mem_edges _).mp he).2.2.2
        exact hl (x,y,z) (by change t < (I.multiplicity (I.label x):ℝ); rw [heq]; exact lt_of_not_ge h)
      · exact hoff _ he
    rw [hh]
    exact mul_nonneg ht hb0

/-- A scaled fractional weight cut into heavy internal edges and light cross-cluster edges. -/
def heavyWeight (I : DenseInstance G C) (w : Edge G C → ℝ)
    (H bad : Finset G) (cls : G → G) : Edge G C → ℝ :=
  keepWeight w (fun e => I.label e.1 ∈ H ∧ e.2.1 ∉ bad ∧ e.2.2 ∉ bad ∧ cls e.2.1 = cls e.2.2)

def lightWeight (I : DenseInstance G C) (w : Edge G C → ℝ) (t : ℝ)
    (cls : G → G) : Edge G C → ℝ :=
  keepWeight w (fun e => (I.multiplicity (I.label e.1):ℝ) ≤ t ∧ cls e.2.1 ≠ cls e.2.2)

/-- The excluded middle band is controlled by its occurrence count. -/
lemma mass_label_cut (I : DenseInstance G C) {w : Edge G C → ℝ}
    (_hw : ∀ e, 0 ≤ w e) (hoff : ∀ e ∉ I.edges, w e = 0)
    (hcap : ∀ x, loadX w x ≤ 1) (S : Finset G) :
    mass (keepWeight w (fun e => I.label e.1 ∈ S)) ≤ ∑ a ∈ S, (I.multiplicity a:ℝ) := by
  classical
  rw [mass_sum_X]
  have hload (x : C) : loadX (keepWeight w fun e => I.label e.1 ∈ S) x =
      if I.label x ∈ S then loadX w x else 0 := by
    by_cases h : I.label x ∈ S <;> simp [loadX, keepWeight, h]
  simp only [hload]
  have hbound (x : C) : (if I.label x ∈ S then loadX w x else 0) ≤
      if x ∈ I.X ∧ I.label x ∈ S then (1:ℝ) else 0 := by
    by_cases hx : x ∈ I.X
    · by_cases hs : I.label x ∈ S <;> simp [hx, hs, hcap]
    · have hzero : loadX w x = 0 := by
        unfold loadX
        apply sum_eq_zero
        intro y _
        apply sum_eq_zero
        intro z _
        exact hoff _ (fun he => hx ((I.mem_edges _).mp he).1)
      simp [hx, hzero]
  apply (sum_le_sum (fun x _ => hbound x)).trans
  have hcount : ∑ x : C, (if x ∈ I.X ∧ I.label x ∈ S then (1:ℝ) else 0) =
      ∑ a ∈ S, (I.multiplicity a:ℝ) := by
    have h1 (x : C) : (if x ∈ I.X ∧ I.label x ∈ S then (1:ℝ) else 0) =
        ∑ a ∈ S, if x ∈ I.X ∧ I.label x = a then 1 else 0 := by
      by_cases hx : x ∈ I.X <;> simp [hx]
    simp_rw [h1]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [show (I.multiplicity a:ℝ) = ∑ _x ∈ I.X.filter (fun x => I.label x = a), (1:ℝ) by simp [DenseInstance.multiplicity]]
    rw [← sum_filter]
    apply sum_congr
    · ext x
      simp
    · simp
  exact hcount.le

omit [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma cut_loadX (w : Edge G C → ℝ) (P : C → Prop) [DecidablePred P] (x : C) :
    loadX (keepWeight w (fun e => P e.1)) x = if P x then loadX w x else 0 := by
  classical
  by_cases h : P x <;> simp [loadX, keepWeight, h]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma cut_loadY (w : Edge G C → ℝ) (P : G → Prop) [DecidablePred P] (y : G) :
    loadY (keepWeight w (fun e => P e.2.1)) y = if P y then loadY w y else 0 := by
  classical
  by_cases h : P y <;> simp [loadY, keepWeight, h]

omit [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma cut_loadZ (w : Edge G C → ℝ) (P : G → Prop) [DecidablePred P] (z : G) :
    loadZ (keepWeight w (fun e => P e.2.2)) z = if P z then loadZ w z else 0 := by
  classical
  by_cases h : P z <;> simp [loadZ, keepWeight, h]

omit [DecidableEq C] [AddCommGroup G] in
lemma mass_badY (w : Edge G C → ℝ) (bad : Finset G) (hc : ∀ y, loadY w y ≤ 1) :
    mass (keepWeight w (fun e => e.2.1 ∈ bad)) ≤ (bad.card:ℝ) := by
  rw [mass_sum_Y]
  simp_rw [cut_loadY]
  calc
    _ ≤ ∑ y : G, if y ∈ bad then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro y _
      by_cases h : y ∈ bad <;> simp [h, hc]
    _ = _ := by simp

omit [DecidableEq C] [AddCommGroup G] in
lemma mass_badZ (w : Edge G C → ℝ) (bad : Finset G) (hc : ∀ z, loadZ w z ≤ 1) :
    mass (keepWeight w (fun e => e.2.2 ∈ bad)) ≤ (bad.card:ℝ) := by
  rw [mass_sum_Z]
  simp_rw [cut_loadZ]
  calc
    _ ≤ ∑ z : G, if z ∈ bad then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro z _
      by_cases h : z ∈ bad <;> simp [h, hc]
    _ = _ := by simp

omit [Fintype G] [DecidableEq G] [DecidableEq C] [AddCommGroup G] in
lemma cut_pairMass (w : Edge G C → ℝ) (P : G → G → Prop) [DecidableRel P] (y z : G) :
    pairMass (keepWeight w (fun e => P e.2.1 e.2.2)) y z = if P y z then pairMass w y z else 0 := by
  classical
  by_cases h : P y z <;> simp [pairMass, keepWeight, h]

omit [DecidableEq C] [AddCommGroup G] in
lemma mass_sameCluster (w : Edge G C → ℝ) (cls : G → G) (B : ℕ) (b : ℝ)
    (hb : 0 ≤ b) (hpair : ∀ y z, pairMass w y z ≤ b)
    (hB : ∀ c, (Finset.univ.filter (fun x => cls x = c)).card ≤ B) :
    mass (keepWeight w (fun e => cls e.2.1 = cls e.2.2)) ≤ (Fintype.card G:ℝ)*B*b := by
  rw [← pairMass_sum]
  calc
    _ = ∑ y : G, ∑ z : G, if cls y = cls z then pairMass w y z else 0 := by
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      exact cut_pairMass w (fun a b => cls a = cls b) y z
    _ ≤ ∑ y : G, ∑ z : G, if cls y = cls z then b else 0 := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro z _
      by_cases h : cls y = cls z <;> simp [h, hpair]
    _ ≤ ∑ _y : G, (B:ℝ)*b := by
      apply sum_le_sum
      intro y _
      have hn : ((Finset.univ.filter (fun z => cls z = cls y)).card:ℝ) ≤ B := by exact_mod_cast hB (cls y)
      rw [← sum_filter]
      simpa only [sum_const, nsmul_eq_mul, eq_comm] using mul_le_mul_of_nonneg_right hn hb
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

omit [Fintype G] [Fintype C] [DecidableEq C] [AddCommGroup G] in
/-- The two cuts stay below the original total degree; heavy and light labels are disjoint. -/
lemma heavy_light_sum_le (I : DenseInstance G C) {w : Edge G C → ℝ}
    (hw : ∀ e, 0 ≤ w e) (H bad : Finset G) (cls : G → G) (t : ℝ)
    (hsep : ∀ a ∈ H, t < (I.multiplicity a:ℝ)) (e : Edge G C) :
    heavyWeight I w H bad cls e + lightWeight I w t cls e ≤ w e := by
  classical
  unfold heavyWeight lightWeight keepWeight
  split
  · rename_i h
    have hl : ¬((I.multiplicity (I.label e.1):ℝ) ≤ t ∧ cls e.2.1 ≠ cls e.2.2) :=
      fun h' => (not_le_of_gt (hsep _ h.1)) h'.1
    simp [hl]
  · split <;> simp [hw]

/-- The discarded mass is controlled by the middle copies, the boundary sites,
and the light mass in same-cluster pairs. -/
lemma partition_mass_loss (I : DenseInstance G C) {w : Edge G C → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hoff : ∀ e ∉ I.edges, w e = 0)
    (hcap : ∀ v, load w v ≤ 1) (H M bad : Finset G) (cls : G → G) (u t b : ℝ)
    (ht : t ≤ u) (hb : 0 ≤ b) (B : ℕ)
    (hH : ∀ a, a ∈ H ↔ u < (I.multiplicity a:ℝ))
    (hM : ∀ a, a ∈ M ↔ t < (I.multiplicity a:ℝ) ∧ (I.multiplicity a:ℝ) ≤ u)
    (hcls : ∀ y z, y ∉ bad → z ∉ bad → z-y ∈ H → cls y = cls z)
    (hB : ∀ c, (univ.filter (fun x => cls x = c)).card ≤ B)
    (hpair : ∀ y z, pairMass (keepWeight w (fun e => (I.multiplicity (I.label e.1):ℝ) ≤ t)) y z ≤ b) :
    mass w ≤ mass (heavyWeight I w H bad cls) + mass (lightWeight I w t cls) +
      (∑ a ∈ M, (I.multiplicity a:ℝ)) + 2*(bad.card:ℝ) + (Fintype.card G:ℝ)*B*b := by
  classical
  let wM := keepWeight w (fun e => I.label e.1 ∈ M)
  let wY := keepWeight w (fun e => e.2.1 ∈ bad)
  let wZ := keepWeight w (fun e => e.2.2 ∈ bad)
  let wS := keepWeight (keepWeight w (fun e => (I.multiplicity (I.label e.1):ℝ) ≤ t))
    (fun e => cls e.2.1 = cls e.2.2)
  have he (e : Edge G C) : w e ≤ heavyWeight I w H bad cls e + lightWeight I w t cls e +
      wM e + wY e + wZ e + wS e := by
    have hnon := hw e
    by_cases hE : e ∈ I.edges
    · have hlabel : I.label e.1 = e.2.2-e.2.1 := eq_sub_iff_add_eq.mpr ((I.mem_edges e).mp hE).2.2.2
      by_cases hheavy : u < (I.multiplicity (I.label e.1):ℝ)
      · have hh := (hH _).mpr hheavy
        have hnlight : ¬(I.multiplicity (I.label e.1):ℝ) ≤ t := not_le_of_gt (ht.trans_lt hheavy)
        have hnmid : I.label e.1 ∉ M := fun hm => (not_le_of_gt hheavy) ((hM _).mp hm).2
        by_cases hy : e.2.1 ∈ bad <;> by_cases hz : e.2.2 ∈ bad
        · simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hnlight, hnmid, hy, hz, hnon]
        · simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hnlight, hnmid, hy, hz]
        · simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hnlight, hnmid, hy, hz]
        · have hs := hcls _ _ hy hz (hlabel ▸ hh)
          simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hnlight, hnmid, hy, hz, hs]
      · have hh : I.label e.1 ∉ H := fun h => hheavy ((hH _).mp h)
        by_cases hlight : (I.multiplicity (I.label e.1):ℝ) ≤ t
        · have hnmid : I.label e.1 ∉ M := fun hm => (not_lt_of_ge hlight) ((hM _).mp hm).1
          by_cases hs : cls e.2.1 = cls e.2.2 <;> by_cases hy : e.2.1 ∈ bad <;> by_cases hz : e.2.2 ∈ bad <;>
            simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hnmid, hlight, hs, hy, hz] <;> linarith
        · have hm := (hM _).mpr ⟨lt_of_not_ge hlight, le_of_not_gt hheavy⟩
          by_cases hy : e.2.1 ∈ bad <;> by_cases hz : e.2.2 ∈ bad <;>
            simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hh, hm, hlight, hy, hz] <;> linarith
    · simp [heavyWeight, lightWeight, keepWeight, wM, wY, wZ, wS, hoff e hE]
  have hmass := mass_mono he
  simp only [mass_add] at hmass
  have hm := mass_label_cut I hw hoff (fun x => hcap (.inl x)) M
  have hy := mass_badY w bad (fun y => hcap (.inr (.inl y)))
  have hz := mass_badZ w bad (fun z => hcap (.inr (.inr z)))
  have hs := mass_sameCluster (keepWeight w (fun e => (I.multiplicity (I.label e.1):ℝ) ≤ t)) cls B b hb hpair hB
  change mass wM ≤ _ at hm
  change mass wY ≤ _ at hy
  change mass wZ ≤ _ at hz
  change mass wS ≤ _ at hs
  linarith

end DenseCyclicSums
