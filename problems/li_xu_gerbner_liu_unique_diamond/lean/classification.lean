module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

/-!
# Uniquely diamond-saturated graphs

All graphs here are ordinary finite simple graphs. A diamond copy uses five
chosen edges; an edge between its two degree-two vertices is allowed in
the host. The order cutoff is the nontriviality convention of Conjecture 1.1.
-/

open scoped BigOperators

@[expose] public section

namespace UniqueDiamond

section Classification

variable {V : Type*}

def TriangleEdge (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

def TriangleVertex (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y, TriangleEdge G x y

theorem tri_symm {G : SimpleGraph V} {x y : V} (h : TriangleEdge G x y) :
    TriangleEdge G y x := by
  obtain ⟨hxy,z,hxz,hyz⟩ := h
  exact ⟨hxy.symm,z,hyz,hxz⟩

theorem tri_symm_iff {G : SimpleGraph V} {x y : V} :
    TriangleEdge G x y ↔ TriangleEdge G y x :=
  ⟨tri_symm,tri_symm⟩

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def commonNbrs (x y : V) : Finset V :=
  Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)

omit [DecidableEq V] in
@[simp] theorem mem_commonNbrs {x y z : V} :
    z ∈ commonNbrs G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [commonNbrs]

def Local : Prop :=
  (∀ x y, G.Adj x y → (commonNbrs G x y).card ≤ 1) ∧
  (∀ x y, x ≠ y → ¬ G.Adj x y →
    ((commonNbrs G x y).card = 2 ∧
      ∀ z ∈ commonNbrs G x y, ¬ TriangleEdge G x z ∧ ¬ TriangleEdge G y z) ∨
    ((commonNbrs G x y).card = 1 ∧
      ∀ z ∈ commonNbrs G x y, (TriangleEdge G x z ∧ ¬ TriangleEdge G y z) ∨
        (¬ TriangleEdge G x z ∧ TriangleEdge G y z)))

theorem common_unique (hG : Local G) {x y u v : V}
    (hxy : G.Adj x y) (hu : u ∈ commonNbrs G x y) (hv : v ∈ commonNbrs G x y) :
    u = v := by
  by_contra h
  have hh : ({u,v} : Finset V) ⊆ commonNbrs G x y := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.elim (fun h => h ▸ hu) (fun h => h ▸ hv)
  have hc := (Finset.card_le_card hh).trans (hG.1 _ _ hxy)
  simp [h] at hc

theorem triNeighbors (hG : Local G) {x y z t : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) (ht : TriangleEdge G x t) :
    t = y ∨ t = z := by
  by_contra h
  push Not at h
  have htY : ¬ G.Adj y t := by
    intro hyt
    exact h.2 (common_unique G hG hxy ((mem_commonNbrs G).2 ⟨ht.1,hyt⟩)
      ((mem_commonNbrs G).2 ⟨hxz,hyz⟩))
  have hx : x ∈ commonNbrs G y t := (mem_commonNbrs G).2 ⟨hxy.symm,ht.1.symm⟩
  have hy : TriangleEdge G y x := ⟨hxy.symm,z,hyz,hxz⟩
  have ht' := tri_symm ht
  rcases hG.2 y t h.1.symm htY with hh | hh
  · exact (hh.2 _ hx).1 hy
  · exact (hh.2 _ hx).elim (fun h => h.2 ht') (fun h => h.1 hy)

noncomputable def triBlock (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => TriangleEdge G x z ∨ z=x ∧ TriangleVertex G x)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_triBlock {x z : V} :
    z ∈ triBlock G x ↔ TriangleEdge G x z ∨ z = x ∧ TriangleVertex G x := by
  classical
  simp [triBlock]

omit [DecidableRel G.Adj] in
theorem triBlock_symm {x z : V} :
    z ∈ triBlock G x ↔ x ∈ triBlock G z := by
  simp only [mem_triBlock]
  constructor
  · rintro (h|⟨rfl,h⟩)
    · exact .inl (tri_symm h)
    · exact .inr ⟨rfl,h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact .inl (tri_symm h)
    · exact .inr ⟨rfl,h⟩

theorem triBlock_eq (hG : Local G) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    triBlock G x = {x,y,z} := by
  ext t
  simp only [mem_triBlock, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (ht|⟨ht,_⟩)
    · exact .inr (triNeighbors G hG hxy hxz hyz ht)
    · exact .inl ht
  · rintro (rfl|rfl|rfl)
    · exact .inr ⟨rfl,y,hxy,z,hxz,hyz⟩
    · exact .inl ⟨hxy,z,hxz,hyz⟩
    · exact .inl ⟨hxz,y,hxy,hyz.symm⟩

omit [DecidableRel G.Adj] in
theorem triBlock_empty {x : V} (h : ¬ TriangleVertex G x) :
    triBlock G x = ∅ := by
  ext z
  simp only [mem_triBlock, Finset.notMem_empty, iff_false]
  exact fun hz => hz.elim (fun h' => h ⟨z,h'⟩) (fun h' => h h'.2)

noncomputable def ind (P : Prop) : ℤ := by classical exact if P then 1 else 0

noncomputable def degree (x : V) : ℤ :=
  (Finset.univ.filter fun z => G.Adj x z).card

noncomputable def weight (x y : V) : ℤ :=
  ind (x=y) + ind (G.Adj x y) + ind (TriangleEdge G x y)

noncomputable def rowSum (x : V) : ℤ := ∑ z : V, weight G x z

noncomputable def triSum (x y : V) : ℤ := ∑ z ∈ triBlock G y, weight G x z

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem weight_symm (x y : V) : weight G x y = weight G y x := by
  unfold weight
  rw [eq_comm (a:=x) (b:=y), G.adj_comm, tri_symm_iff]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem weight_self (x : V) : weight G x x = 1 := by
  classical
  simp [weight,ind,TriangleEdge]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem weight_nonedge {x y : V} (hxy : x ≠ y) (h : ¬ G.Adj x y) :
    weight G x y = 0 := by
  classical
  simp [weight, ind, hxy, h, TriangleEdge]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem weight_tri {x y : V} (h : TriangleEdge G x y) :
    weight G x y = 2 := by
  classical
  have hne : x ≠ y := h.1.ne
  simp [weight, ind, hne, h, h.1]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem weight_plain {x y : V} (h : G.Adj x y) (ht : ¬ TriangleEdge G x y) :
    weight G x y = 1 := by
  classical
  have hne : x ≠ y := h.ne
  simp [weight, ind, hne, h, ht]

omit [DecidableEq V] in
theorem ind_sum (P : V → Prop) [DecidablePred P] :
    (∑ z : V, ind (P z)) = (Finset.univ.filter P).card := by
  classical
  have hh : (∑ z ∈ Finset.univ.filter P, (1:ℤ)) =
      (∑ z : V, ind (P z)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : P z <;> simp [h,ind]
  rw [← hh]
  simp

theorem ind_eq_sum (x : V) : (∑ z : V, ind (x=z)) = 1 := by
  rw [ind_sum]
  have hs : Finset.univ.filter (fun z => x=z) = {x} := by
    ext z
    simp [eq_comm]
  simp [hs]

theorem triCount (hG : Local G) (x : V) :
    (∑ z : V, ind (TriangleEdge G x z)) = 2 * ind (TriangleVertex G x) := by
  classical
  rw [ind_sum]
  by_cases h : TriangleVertex G x
  · obtain ⟨y,hxy,z,hxz,hyz⟩ := h
    have ht : TriangleVertex G x := ⟨y,hxy,z,hxz,hyz⟩
    have hset : Finset.univ.filter (fun t => TriangleEdge G x t) = {y,z} := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · exact triNeighbors G hG hxy hxz hyz
      · rintro (rfl|rfl)
        · exact ⟨hxy,z,hxz,hyz⟩
        · exact ⟨hxz,y,hxy,hyz.symm⟩
    simp [ind,ht,hset,hyz.ne]
  · have hh (t : V) : ¬ TriangleEdge G x t := fun ht => h ⟨t,ht⟩
    simp [hh,ind,h]

theorem rowSum_eq (hG : Local G) (x : V) :
    rowSum G x = degree G x + 1 + 2 * ind (TriangleVertex G x) := by
  classical
  unfold rowSum weight
  simp only [Finset.sum_add_distrib]
  rw [triCount G hG,ind_sum (G.Adj x)]
  have he : (∑ z : V, ind (x=z)) = 1 := ind_eq_sum x
  rw [he]
  simp [degree,add_comm]


noncomputable def square (x y : V) : ℤ := ∑ z : V, weight G x z * weight G y z

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem square_symm (x y : V) : square G x y = square G y x := by
  unfold square
  apply Finset.sum_congr rfl
  intro z _
  exact mul_comm _ _

theorem square_offdiag {x y : V} (hne : x ≠ y) :
    square G x y = 2 * weight G x y +
        ∑ z ∈ commonNbrs G x y, weight G x z * weight G y z := by
  classical
  let f : V → ℤ := fun z => weight G x z * weight G y z
  have hex : (∑ z : V, f z) = (∑ z ∈ Finset.univ.erase x, f z) + f x :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ x)).symm
  have hmy : y ∈ (Finset.univ : Finset V).erase x := by simp [hne.symm]
  have hey : (∑ z ∈ Finset.univ.erase x, f z) =
      (∑ z ∈ (Finset.univ.erase x).erase y, f z) + f y :=
    (Finset.sum_erase_add _ _ hmy).symm
  have hsub : commonNbrs G x y ⊆ (Finset.univ.erase x).erase y := by
    intro z hz
    obtain ⟨hxz,hyz⟩ := (mem_commonNbrs G).1 hz
    simp [hxz.ne.symm,hyz.ne.symm]
  have hzsum : (∑ z ∈ commonNbrs G x y, f z) =
      ∑ z ∈ (Finset.univ.erase x).erase y, f z := by
    refine Finset.sum_subset hsub ?_
    intro z hz hz'
    have hzX : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzY : z ≠ y := (Finset.mem_erase.mp hz).1
    by_cases h : G.Adj x z
    · have h' : ¬ G.Adj y z := fun hyz => hz' ((mem_commonNbrs G).2 ⟨h,hyz⟩)
      simp [f,weight_nonedge G hzY.symm h']
    · simp [f,weight_nonedge G hzX.symm h]
  change (∑ z : V, f z) = 2 * weight G x y + ∑ z ∈ commonNbrs G x y, f z
  rw [hex,hey,← hzsum]
  simp only [f,weight_self,one_mul,mul_one]
  rw [weight_symm G y x]
  ring

theorem square_formula (hG : Local G) (x y : V) :
    square G x y = 2 + 6 * ind (x ∈ triBlock G y) +
      (if x=y then degree G x-1 else 0) := by
  classical
  by_cases hxy : x=y
  · subst y
    have hh (z : V) : weight G x z * weight G x z =
        ind (x=z) + ind (G.Adj x z) + 3 * ind (TriangleEdge G x z) := by
      by_cases h : x=z
      · subst z
        simp [ind,TriangleEdge,weight_self]
      · by_cases ht : TriangleEdge G x z
        · simp [weight_tri G ht,h,ht,ht.1,ind]
        · by_cases ha : G.Adj x z
          · simp [weight_plain G ha ht,h,ha,ht,ind]
          · simp [weight_nonedge G h ha,h,ha,ht,ind]
    unfold square
    simp_rw [hh]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [triCount G hG,ind_sum (G.Adj x)]
    have he : (∑ z : V, ind (x=z)) = 1 := ind_eq_sum x
    rw [he]
    have hb : (x ∈ triBlock G x) ↔ TriangleVertex G x := by
      simp [TriangleEdge]
    simp only [degree, ite_true]
    rw [show ind (x ∈ triBlock G x) = ind (TriangleVertex G x) from congrArg ind (propext hb)]
    ring
  · rw [square_offdiag G hxy]
    by_cases ht : TriangleEdge G x y
    · obtain ⟨h,z,hxz,hyz⟩ := ht
      have ht' : TriangleEdge G x y := ⟨h,z,hxz,hyz⟩
      have hz : z ∈ commonNbrs G x y := (mem_commonNbrs G).2 ⟨hxz,hyz⟩
      have hs : commonNbrs G x y = {z} := by
        ext t
        simp only [Finset.mem_singleton]
        exact ⟨fun hm => common_unique G hG h hm hz, fun he => he ▸ hz⟩
      have hzX : TriangleEdge G x z := ⟨hxz,y,h,hyz.symm⟩
      have hzY : TriangleEdge G y z := ⟨hyz,x,h.symm,hxz.symm⟩
      have hb : x ∈ triBlock G y := (mem_triBlock G).2 (.inl (tri_symm ht'))
      simp [hxy,hs,hb,weight_tri G ht',weight_tri G hzX,weight_tri G hzY,ind]
    · have hb : x ∉ triBlock G y := by
        intro hh
        rcases (mem_triBlock G).1 hh with hh | hh
        · exact ht (tri_symm hh)
        · exact hxy hh.1
      by_cases ha : G.Adj x y
      · have hs : commonNbrs G x y = ∅ := by
          ext z
          simp only [mem_commonNbrs, Finset.notMem_empty, iff_false]
          exact fun hz => ht ⟨ha,z,hz.1,hz.2⟩
        simp [hxy,hb,hs,weight_plain G ha ht,ind]
      · rcases hG.2 x y hxy ha with hh | hh
        · have hs : (∑ z ∈ commonNbrs G x y, weight G x z * weight G y z) = 2 := by
            calc
              _ = ∑ z ∈ commonNbrs G x y, (1:ℤ) := by
                apply Finset.sum_congr rfl
                intro z hz
                obtain ⟨hxz,hyz⟩ := (mem_commonNbrs G).1 hz
                obtain ⟨hx,hy⟩ := hh.2 z hz
                simp [weight_plain G hxz hx,weight_plain G hyz hy]
              _ = 2 := by simp [hh.1]
          simp [hxy,hb,hs,weight_nonedge G hxy ha,ind]
        · have hs : (∑ z ∈ commonNbrs G x y, weight G x z * weight G y z) = 2 := by
            calc
              _ = ∑ z ∈ commonNbrs G x y, (2:ℤ) := by
                apply Finset.sum_congr rfl
                intro z hz
                obtain ⟨hxz,hyz⟩ := (mem_commonNbrs G).1 hz
                rcases hh.2 z hz with ⟨hx,hy⟩ | ⟨hx,hy⟩
                · simp [weight_tri G hx,weight_plain G hyz hy]
                · simp [weight_plain G hxz hx,weight_tri G hy]
              _ = 2 := by simp [hh.1]
          simp [hxy,hb,hs,weight_nonedge G hxy ha,ind]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem square_comm (x y : V) :
    (∑ z : V, weight G x z * square G z y) =
      ∑ z : V, square G x z * weight G y z := by
  unfold square
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  rw [weight_symm G z w]
  ring

theorem square_mul_form (hG : Local G) (x y : V) :
    (∑ z : V, weight G x z * square G z y) =
      2 * rowSum G x + 6 * triSum G x y + weight G x y * (degree G y-1) := by
  classical
  simp_rw [square_formula G hG, mul_add, Finset.sum_add_distrib]
  have hc : (∑ z : V, weight G x z * 2) = 2 * rowSum G x := by
    rw [rowSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hb : (∑ z : V, weight G x z * (6 * ind (z ∈ triBlock G y))) =
      6 * triSum G x y := by
    rw [triSum,Finset.mul_sum]
    conv_rhs => rw [show triBlock G y = Finset.univ.filter (fun z => z ∈ triBlock G y) by ext z; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z ∈ triBlock G y <;> simp only [h,ind,ite_true,ite_false] <;> ring
  have hd : (∑ z : V, weight G x z * (if z=y then degree G z-1 else 0)) =
      weight G x y * (degree G y-1) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ h
      simp [h]
    · simp
  rw [hc,hb,hd]

theorem degree_identity (hG : Local G) (x y : V) :
    0 = (2-weight G x y) * (degree G x-degree G y) +
      4 * (ind (TriangleVertex G x)-ind (TriangleVertex G y)) +
      6 * (triSum G x y-triSum G y x) := by
  have hr : (∑ z : V, square G x z * weight G y z) =
      ∑ z : V, weight G y z * square G z x := by
    apply Finset.sum_congr rfl
    intro z _
    rw [square_symm G x z, mul_comm]
  have h := square_comm G x y
  rw [hr,square_mul_form G hG,square_mul_form G hG,
    rowSum_eq G hG,rowSum_eq G hG,weight_symm G y x] at h
  calc
    0 = _ := (sub_eq_zero.mpr h).symm
    _ = _ := by ring

omit [DecidableRel G.Adj] in
theorem vertex_of_mem_block {x z : V} (hz : z ∈ triBlock G x) :
    TriangleVertex G x ∧ TriangleVertex G z := by
  rcases (mem_triBlock G).1 hz with ht | ⟨rfl, ht⟩
  · exact ⟨⟨z,ht⟩,⟨x,tri_symm ht⟩⟩
  · exact ⟨ht,ht⟩

omit [DecidableRel G.Adj] in
theorem mem_block_self {x : V} (h : TriangleVertex G x) : x ∈ triBlock G x :=
  (mem_triBlock G).2 (.inr ⟨rfl,h⟩)

theorem block_eq_of_mem (hG : Local G) {x z : V} (hz : z ∈ triBlock G x) :
    triBlock G z = triBlock G x := by
  rcases (mem_triBlock G).1 hz with ⟨hxz,t,hxt,hzt⟩ | ⟨rfl,_⟩
  · rw [triBlock_eq G hG hxz hxt hzt, triBlock_eq G hG hxz.symm hzt hxt]
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rfl

theorem block_pair (hG : Local G) {u v x : V}
    (hu : u ∈ triBlock G x) (hv : v ∈ triBlock G x) (hne : u ≠ v) :
    TriangleEdge G u v := by
  rw [← block_eq_of_mem G hG hu] at hv
  exact ((mem_triBlock G).1 hv).elim id (fun h => False.elim (hne h.1.symm))

theorem not_tri_cross (hG : Local G) {x y z : V} (hx : x ∉ triBlock G y)
    (hz : z ∈ triBlock G y) : ¬ TriangleEdge G x z := by
  intro ht
  apply hx
  rw [← block_eq_of_mem G hG hz]
  exact (mem_triBlock G).2 (.inl (tri_symm ht))

theorem attachment_unique (hG : Local G) {x y u v : V} (hx : x ∉ triBlock G y)
    (hu : u ∈ triBlock G y) (hv : v ∈ triBlock G y)
    (hxu : G.Adj x u) (hxv : G.Adj x v) : u = v := by
  by_contra hne
  exact not_tri_cross G hG hx hu ⟨hxu,v,hxv,(block_pair G hG hu hv hne).1⟩

theorem triSum_cross (hG : Local G) {x y : V} (hx : x ∉ triBlock G y) :
    triSum G x y = ind (∃ z ∈ triBlock G y, G.Adj x z) := by
  classical
  by_cases he : ∃ z ∈ triBlock G y, G.Adj x z
  · obtain ⟨z,hz,hxz⟩ := he
    have hex : ∃ z ∈ triBlock G y, G.Adj x z := ⟨z,hz,hxz⟩
    rw [triSum, Finset.sum_eq_single z, weight_plain G hxz (not_tri_cross G hG hx hz)]
    · rw [ind,ite_eq_left hex]
    · intro u hu hne
      refine weight_nonedge G (fun h => hx (h.symm ▸ hu)) ?_
      exact fun ha => hne (attachment_unique G hG hx hu hz ha hxz)
    · exact fun h => False.elim (h hz)
  · have hh (z : V) (hz : z ∈ triBlock G y) : weight G x z = 0 := by
      exact weight_nonedge G (fun h => hx (h.symm ▸ hz)) (fun h => he ⟨z,hz,h⟩)
    rw [triSum,Finset.sum_eq_zero hh,ind,ite_eq_right he]

omit [DecidableEq V] in
theorem common_exists (hG : Local G) {x y : V} (hxy : x ≠ y) (ha : ¬ G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  have hc : 0 < (commonNbrs G x y).card := by
    rcases hG.2 x y hxy ha with h | h <;> omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hc
  exact ⟨z,(mem_commonNbrs G).1 hz⟩

theorem cross_edge (hG : Local G) {x y u v : V}
    (hx : x ∈ triBlock G x) (hy : y ∈ triBlock G y)
    (hd : y ∉ triBlock G x) (hxy : G.Adj x y)
    (hu : u ∈ triBlock G x) (hv : v ∈ triBlock G y) (huv : G.Adj u v) :
    u = x ∧ v = y := by
  have hd' : x ∉ triBlock G y := fun h => hd ((triBlock_symm G).1 h)
  by_cases hux : u = x
  · subst u
    exact ⟨rfl,attachment_unique G hG hd' hv hy huv hxy⟩
  · by_cases hvy : v = y
    · subst v
      exact False.elim (hux (attachment_unique G hG hd hu hx huv.symm hxy.symm))
    · have hnxv : ¬ G.Adj x v :=
        fun h => hvy (attachment_unique G hG hd' hv hy h hxy)
      have hxt : x ≠ v := fun h => hd' (h.symm ▸ hv)
      have hxu := block_pair G hG hx hu (Ne.symm hux)
      have hvy' := block_pair G hG hy hv (Ne.symm hvy)
      have hmU : u ∈ commonNbrs G x v := (mem_commonNbrs G).2 ⟨hxu.1,huv.symm⟩
      have hmY : y ∈ commonNbrs G x v := (mem_commonNbrs G).2 ⟨hxy,hvy'.1.symm⟩
      exfalso
      rcases hG.2 x v hxt hnxv with hh | hh
      · exact (hh.2 _ hmU).1 hxu
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh.1
        rw [hi, Finset.mem_singleton] at hmU hmY
        exact hd ((hmU.trans hmY.symm) ▸ hu)

theorem outside_degree (hG : Local G) {x y : V}
    (hx : ¬ TriangleVertex G x) (hy : ¬ TriangleVertex G y) :
    degree G x = degree G y := by
  by_cases hne : x = y
  · subst y
    rfl
  · have h := degree_identity G hG x y
    simp only [triSum, triBlock_empty G hx, triBlock_empty G hy, Finset.sum_empty,
      ind, ite_eq_right hx, ite_eq_right hy] at h
    by_cases ha : G.Adj x y
    · rw [weight_plain G ha (fun h => hx ⟨y,h⟩)] at h
      omega
    · rw [weight_nonedge G hne ha] at h
      omega

theorem mixed_degree (hG : Local G) {x y : V}
    (hx : ¬ TriangleVertex G x) (hy : TriangleVertex G y) :
    degree G y =
      if G.Adj x y then degree G x + 2
      else if (∃ z ∈ triBlock G y, G.Adj x z) then degree G x + 1
      else degree G x - 2 := by
  classical
  have hxb : x ∉ triBlock G y := fun h => hx (vertex_of_mem_block G h).2
  have h := degree_identity G hG x y
  rw [triSum_cross G hG hxb] at h
  simp only [ind, ite_eq_right hx, ite_eq_left hy] at h
  have hn : triSum G y x = 0 := by simp [triSum,triBlock_empty G hx]
  rw [hn] at h
  by_cases ha : G.Adj x y
  · have he : ∃ z ∈ triBlock G y, G.Adj x z := ⟨y,mem_block_self G hy,ha⟩
    simp only [ite_eq_left he, ite_eq_left ha, weight_plain G ha (fun t => hx ⟨y,t⟩)] at h ⊢
    omega
  · have hne : x ≠ y := fun e => hx (e.symm ▸ hy)
    rw [weight_nonedge G hne ha] at h
    by_cases he : ∃ z ∈ triBlock G y, G.Adj x z
    · simp only [ite_eq_right ha, ite_eq_left he] at h ⊢
      omega
    · simp only [ite_eq_right ha, ite_eq_right he] at h ⊢
      omega

theorem linked_edge_degree (hG : Local G) {x y : V}
    (hx : TriangleVertex G x) (hy : TriangleVertex G y)
    (hb : y ∉ triBlock G x) (ha : G.Adj x y) :
    degree G x = degree G y := by
  have hb' : x ∉ triBlock G y := fun h => hb ((triBlock_symm G).1 h)
  have he : ∃ z ∈ triBlock G y, G.Adj x z := ⟨y,mem_block_self G hy,ha⟩
  have he' : ∃ z ∈ triBlock G x, G.Adj y z := ⟨x,mem_block_self G hx,ha.symm⟩
  have h := degree_identity G hG x y
  simp only [triSum_cross G hG hb,triSum_cross G hG hb',ind,
    ite_eq_left hx,ite_eq_left hy,ite_eq_left he,ite_eq_left he',
    weight_plain G ha (not_tri_cross G hG hb' (mem_block_self G hy))] at h
  omega

theorem linked_other_degree (hG : Local G) {x y u : V}
    (hy : TriangleVertex G y) (hb : y ∉ triBlock G x) (ha : G.Adj x y)
    (hu : u ∈ triBlock G x) (hne : u ≠ x) :
    degree G u = degree G x + 3 := by
  have hx := (vertex_of_mem_block G hu).1
  have hut := (vertex_of_mem_block G hu).2
  have hu' : u ∉ triBlock G y := by
    intro hyu
    exact hb ((block_eq_of_mem G hG hu) ▸ (triBlock_symm G).1 hyu)
  have hu'' : y ∉ triBlock G u := fun h => hu' ((triBlock_symm G).1 h)
  have he : ¬ ∃ z ∈ triBlock G y, G.Adj u z := by
    rintro ⟨z,hz,haz⟩
    exact hne (cross_edge G hG (mem_block_self G hx) (mem_block_self G hy)
      hb ha hu hz haz).1
  have he' : ∃ z ∈ triBlock G u, G.Adj y z := by
    rw [block_eq_of_mem G hG hu]
    exact ⟨x,mem_block_self G hx,ha.symm⟩
  have hn : ¬ G.Adj u y := fun h => he ⟨y,mem_block_self G hy,h⟩
  have hne' : u ≠ y := fun h => hb (h ▸ hu)
  have h := degree_identity G hG u y
  simp only [weight_nonedge G hne' hn, ind, ite_eq_left hy, ite_eq_left hut,
    triSum_cross G hG hu', triSum_cross G hG hu'', ite_eq_right he, ite_eq_left he'] at h
  have hd := linked_edge_degree G hG hx hy hb ha
  omega

theorem unlinked_degree (hG : Local G) {x y : V}
    (hx : TriangleVertex G x) (hy : TriangleVertex G y) (hb : y ∉ triBlock G x)
    (hn : ∀ u ∈ triBlock G x, ∀ v ∈ triBlock G y, ¬ G.Adj u v) :
    degree G x = degree G y := by
  have hb' : x ∉ triBlock G y := fun h => hb ((triBlock_symm G).1 h)
  have hxm := mem_block_self G hx
  have hym := mem_block_self G hy
  have hne : x ≠ y := fun h => hb (h ▸ hxm)
  have hno : ¬ ∃ z ∈ triBlock G y, G.Adj x z := fun ⟨z,hz,hxz⟩ => hn x hxm z hz hxz
  have hno' : ¬ ∃ z ∈ triBlock G x, G.Adj y z := fun ⟨z,hz,hyz⟩ => hn z hz y hym hyz.symm
  have h := degree_identity G hG x y
  simp only [weight_nonedge G hne (hn x hxm y hym), ind, ite_eq_left hx, ite_eq_left hy,
    triSum_cross G hG hb, triSum_cross G hG hb', ite_eq_right hno, ite_eq_right hno'] at h
  omega

/-- The paw: a triangle with one additional pendant vertex. -/
def Paw : Prop :=
  ∃ x r u v : V, x ≠ r ∧ x ≠ u ∧ x ≠ v ∧ r ≠ u ∧ r ≠ v ∧ u ≠ v ∧
    (∀ z : V, z = x ∨ z = r ∨ z = u ∨ z = v) ∧
    G.Adj r u ∧ G.Adj r v ∧ G.Adj u v ∧ G.Adj r x ∧
      ¬ G.Adj x u ∧ ¬ G.Adj x v

/-- A triangle-free strongly regular graph with nonadjacent codegree two. -/
def StronglyRegularTwo : Prop :=
  (∀ x y, degree G x = degree G y) ∧
    (∀ x y, G.Adj x y → (commonNbrs G x y).card = 0) ∧
    (∀ x y, x ≠ y → ¬ G.Adj x y → (commonNbrs G x y).card = 2)

omit [DecidableEq V] in
theorem deg_nonneg (x : V) : 0 ≤ degree G x := by
  unfold degree
  omega

theorem deg_one_of (x r : V) (h : ∀ z, G.Adj x z ↔ z = r) : degree G x = 1 := by
  have he : Finset.univ.filter (G.Adj x) = {r} := by
    ext z
    simp [h]
  simp [degree,he]

theorem deg_two_of (x u v : V) (hne : u ≠ v)
    (h : ∀ z, G.Adj x z ↔ z = u ∨ z = v) : degree G x = 2 := by
  have he : Finset.univ.filter (G.Adj x) = {u,v} := by
    ext z
    simp [h]
  simp [degree,he,hne]

theorem exists_block_outside (hG : Local G) (hcard : 4 ≤ Fintype.card V)
    {x : V} (hx : TriangleVertex G x) : ∃ y, y ∉ triBlock G x := by
  classical
  by_contra! h
  have he : triBlock G x = Finset.univ := Finset.eq_univ_of_forall h
  obtain ⟨y,hxy,z,hxz,hyz⟩ := hx
  have hs : ({x,y,z} : Finset V).card ≤ 3 := by
    calc
      _ ≤ ({y,z} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by simp [hyz.ne]
  rw [← triBlock_eq G hG hxy hxz hyz,he,Finset.card_univ] at hs
  omega

theorem cross_attachment_exists (hG : Local G) {x y : V}
    (hx : x ∈ triBlock G x) (hy : y ∉ triBlock G x) :
    ∃ a ∈ triBlock G x, ∃ b ∉ triBlock G x, G.Adj a b := by
  by_cases ha : G.Adj x y
  · exact ⟨x,hx,y,hy,ha⟩
  · have hne : x ≠ y := fun e => hy (e ▸ hx)
    obtain ⟨z,hxz,hyz⟩ := common_exists G hG hne ha
    by_cases hz : z ∈ triBlock G x
    · exact ⟨z,hz,y,hy,hyz.symm⟩
    · exact ⟨x,hx,z,hz,hxz⟩

theorem no_all_triangles (hG : Local G) (hcard : 4 ≤ Fintype.card V)
    (ht : ∀ x, TriangleVertex G x) : False := by
  classical
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.choice hV
  obtain ⟨y,hy⟩ := exists_block_outside G hG hcard (ht x)
  obtain ⟨a,ha,b,hb,hab⟩ := cross_attachment_exists G hG (mem_block_self G (ht x)) hy
  rw [← block_eq_of_mem G hG ha] at hb
  obtain ⟨u,hau,v,hav,huv⟩ := ht a
  have hau' : u ∈ triBlock G a := (mem_triBlock G).2 (.inl ⟨hau,v,hav,huv⟩)
  have he := linked_other_degree G hG (ht b) hb hab hau' hau.ne.symm
  have hno (w : V) (huw : G.Adj u w) : w ∈ triBlock G u := by
    by_contra hn
    have ham : a ∈ triBlock G u := (triBlock_symm G).1 hau'
    have h' := linked_other_degree G hG (ht w) hn huw ham hau.ne
    omega
  have hud : degree G u = 2 := by
    apply deg_two_of G u a v hav.ne
    intro w
    constructor
    · intro huw
      have hw := hno w huw
      rw [block_eq_of_mem G hG hau', triBlock_eq G hG hau hav huv] at hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with h | h | h
      · exact .inl h
      · exact False.elim (huw.ne h.symm)
      · exact .inr h
    · rintro (rfl|rfl)
      · exact hau.symm
      · exact huv
  have had := deg_nonneg G a
  omega

omit [DecidableEq V] in
theorem mixed_edge_exists (hG : Local G) {x y : V}
    (hx : ¬ TriangleVertex G x) (hy : TriangleVertex G y) :
    ∃ a b, ¬ TriangleVertex G a ∧ TriangleVertex G b ∧ G.Adj a b := by
  by_cases ha : G.Adj x y
  · exact ⟨x,y,hx,hy,ha⟩
  · have hne : x ≠ y := fun e => hx (e.symm ▸ hy)
    obtain ⟨z,hxz,hyz⟩ := common_exists G hG hne ha
    by_cases hz : TriangleVertex G z
    · exact ⟨x,z,hx,hz,hxz⟩
    · exact ⟨z,y,hz,hy,hyz.symm⟩

theorem mixed_is_paw (hG : Local G) {x r : V} (hx : ¬ TriangleVertex G x)
    (hr : TriangleVertex G r) (hxr : G.Adj x r) : Paw G := by
  classical
  obtain ⟨u,hru,v,hrv,huv⟩ := hr
  have hr' : TriangleVertex G r := ⟨u,hru,v,hrv,huv⟩
  have hB := triBlock_eq G hG hru hrv huv
  have hrB := mem_block_self G hr'
  have huB : u ∈ triBlock G r := by rw [hB]; simp
  have hvB : v ∈ triBlock G r := by rw [hB]; simp
  have hxB : x ∉ triBlock G r := fun h => hx (vertex_of_mem_block G h).2
  have hDeg (t : V) (ht : t ∈ triBlock G r) :
      degree G t = if t=r then degree G x+2 else degree G x+1 := by
    have ht' := (vertex_of_mem_block G ht).2
    have hd := mixed_degree G hG hx ht'
    rw [block_eq_of_mem G hG ht] at hd
    by_cases he : t=r
    · subst t
      simpa only [ite_true,ite_eq_left hxr] using hd
    · have hna : ¬ G.Adj x t :=
        fun ha => he (attachment_unique G hG hxB ht hrB ha hxr)
      have hs : ∃ z ∈ triBlock G r, G.Adj x z := ⟨r,hrB,hxr⟩
      simpa only [ite_eq_right he,ite_eq_right hna,ite_eq_left hs] using hd
  have hrd : degree G r = degree G x+2 := by simpa only [ite_true] using hDeg r hrB
  have hud : degree G u = degree G x+1 := by simpa only [ite_eq_right hru.ne.symm] using hDeg u huB
  have hAll (t : V) (ht : TriangleVertex G t) : t ∈ triBlock G r := by
    by_contra htB
    by_cases h : ∃ a ∈ triBlock G r, ∃ b ∈ triBlock G t, G.Adj a b
    · obtain ⟨a,ha,b,hb,hab⟩ := h
      have hbb : b ∉ triBlock G a := by
        intro h'
        apply htB
        rw [← block_eq_of_mem G hG ha,← block_eq_of_mem G hG h']
        exact (triBlock_symm G).1 hb
      obtain ⟨w,haw,q,haq,hwq⟩ := (vertex_of_mem_block G ha).2
      have hw : w ∈ triBlock G a := (mem_triBlock G).2 (.inl ⟨haw,q,haq,hwq⟩)
      have hwB : w ∈ triBlock G r := (block_eq_of_mem G hG ha) ▸ hw
      have he := linked_other_degree G hG (vertex_of_mem_block G hb).2 hbb hab hw haw.ne.symm
      have hda := hDeg a ha
      have hdw := hDeg w hwB
      split at hda <;> split at hdw <;> omega
    · have hnr : ∀ a ∈ triBlock G r, ∀ b ∈ triBlock G t, ¬ G.Adj a b :=
        fun a ha b hb hab => h ⟨a,ha,b,hb,hab⟩
      have hnu : ∀ a ∈ triBlock G u, ∀ b ∈ triBlock G t, ¬ G.Adj a b := by
        rwa [block_eq_of_mem G hG huB]
      have htu : t ∉ triBlock G u := fun h' => htB ((block_eq_of_mem G hG huB) ▸ h')
      have h1 := unlinked_degree G hG hr' ht htB hnr
      have h2 := unlinked_degree G hG (vertex_of_mem_block G huB).2 ht htu hnu
      omega
  have hOut (t : V) (ht : ¬ TriangleVertex G t) : G.Adj t r := by
    by_contra hn
    have he := mixed_degree G hG ht hr'
    have hd := outside_degree G hG ht hx
    rw [ite_eq_right hn] at he
    split at he <;> omega
  have hOnly (t z : V) (ht : ¬ TriangleVertex G t) (htz : G.Adj t z) : z=r := by
    by_cases hz : TriangleVertex G z
    · exact attachment_unique G hG (fun h => ht (vertex_of_mem_block G h).2)
        (hAll z hz) hrB htz (hOut t ht)
    · exact False.elim (ht ⟨z,htz,r,hOut t ht,hOut z hz⟩)
  have hxd : degree G x = 1 := deg_one_of G x r (fun z =>
    ⟨hOnly x z hx, fun e => e.symm ▸ hxr⟩)
  have hr3 : degree G r = 3 := by omega
  have hxu : x ≠ u := fun e => hx (e.symm ▸ (vertex_of_mem_block G huB).2)
  have hxv : x ≠ v := fun e => hx (e.symm ▸ (vertex_of_mem_block G hvB).2)
  have hExh (t : V) : t=x ∨ t=r ∨ t=u ∨ t=v := by
    by_cases ht : TriangleVertex G t
    · have htB := hAll t ht
      rw [hB] at htB
      exact .inr (by simpa only [Finset.mem_insert,Finset.mem_singleton] using htB)
    · left
      by_contra htx
      have tu : t ≠ u := fun e => ht (e.symm ▸ (vertex_of_mem_block G huB).2)
      have tv : t ≠ v := fun e => ht (e.symm ▸ (vertex_of_mem_block G hvB).2)
      have hIncl : ({t,x,u,v} : Finset V) ⊆ Finset.univ.filter (G.Adj r) := by
        intro w hw
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rcases hw with e | e | e | e
        · exact e.symm ▸ (hOut t ht).symm
        · exact e.symm ▸ hxr.symm
        · exact e.symm ▸ hru
        · exact e.symm ▸ hrv
      have hc := Finset.card_le_card hIncl
      have hf : ({t,x,u,v} : Finset V).card = 4 := by
        simp [Finset.card_insert_of_notMem,htx,tu,tv,hxu,hxv,huv.ne]
      rw [hf] at hc
      have hc' : (4 : ℤ) ≤ degree G r := by
        have hcast := Int.ofNat_le.mpr hc
        exact hcast
      omega
  exact ⟨x,r,u,v,hxr.ne,hxu,hxv,hru.ne,hrv.ne,huv.ne,hExh,hru,hrv,huv,hxr.symm,
    fun h => hru.ne ((hOnly x u hx h).symm),fun h => hrv.ne ((hOnly x v hx h).symm)⟩

theorem triangle_free_regular (hG : Local G) (hT : ∀ x, ¬ TriangleVertex G x) :
    StronglyRegularTwo G := by
  refine ⟨fun x y => outside_degree G hG (hT x) (hT y), ?_, ?_⟩
  · intro x y hxy
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hxz,hyz⟩ := (mem_commonNbrs G).1 hz
    exact hT x ⟨y,hxy,z,hxz,hyz⟩
  · intro x y hxy hn
    rcases hG.2 x y hxy hn with h | h
    · exact h.1
    · obtain ⟨z,hz⟩ := common_exists G hG hxy hn
      rcases h.2 z ((mem_commonNbrs G).2 hz) with h' | h'
      · exact False.elim (hT x ⟨z,h'.1⟩)
      · exact False.elim (hT y ⟨z,h'.2⟩)

/-- The diamond classification in terms of local common-neighbor conditions. -/
theorem classify_local (hcard : 4 ≤ Fintype.card V) (hG : Local G) :
    Paw G ∨ StronglyRegularTwo G := by
  classical
  by_cases he : ∃ x, TriangleVertex G x
  · obtain ⟨y,hy⟩ := he
    by_cases hO : ∃ x, ¬ TriangleVertex G x
    · obtain ⟨x,hx⟩ := hO
      obtain ⟨a,b,ha,hb,hab⟩ := mixed_edge_exists G hG hx hy
      exact .inl (mixed_is_paw G hG ha hb hab)
    · exact False.elim (no_all_triangles G hG hcard (fun x => by
        by_contra h; exact hO ⟨x,h⟩))
  · exact .inr (triangle_free_regular G hG (fun x h => he ⟨x,h⟩))

omit [DecidableEq V] in
theorem regular_is_local (h : StronglyRegularTwo G) : Local G := by
  obtain ⟨_,hAdj,hNon⟩ := h
  refine ⟨fun x y e => by rw [hAdj x y e]; decide, ?_⟩
  intro x y he hn
  refine .inl ⟨hNon x y he hn,?_⟩
  intro z _
  have noTri (a b : V) : ¬ TriangleEdge G a b := by
    rintro ⟨hab,c,hac,hbc⟩
    have hc : c ∈ commonNbrs G a b := (mem_commonNbrs G).2 ⟨hac,hbc⟩
    have hm := Finset.card_pos.mpr ⟨c,hc⟩
    rw [hAdj a b hab] at hm
    omega
  exact ⟨noTri x z,noTri y z⟩

omit [DecidableEq V] in
theorem paw_is_local (h : Paw G) : Local G := by
  classical
  obtain ⟨x,r,u,v,hxr,hxu,hxv,hru,hrv,huv,hex,aru,arv,auv,arx,nxu,nxv⟩ := h
  have nX (z : V) : G.Adj x z ↔ z = r := by
    rcases hex z with rfl | rfl | rfl | rfl
    · simp [hxr]
    · simp [arx.symm]
    · simp [hru.symm,nxu]
    · simp [hrv.symm,nxv]
  have nR (z : V) : G.Adj r z ↔ z ≠ r := by
    rcases hex z with rfl | rfl | rfl | rfl
    · simp [hxr,arx]
    · simp
    · simp [hru.symm,aru]
    · simp [hrv.symm,arv]
  have nU (z : V) : G.Adj u z ↔ z = r ∨ z = v := by
    rcases hex z with rfl | rfl | rfl | rfl
    · simpa only [hxr,hxv,or_self,iff_false] using
        (show ¬ G.Adj u _ from fun h => nxu h.symm)
    · simp [aru.symm]
    · simp [hru.symm,huv]
    · simp [auv]
  have nV (z : V) : G.Adj v z ↔ z = r ∨ z = u := by
    rcases hex z with rfl | rfl | rfl | rfl
    · simpa only [hxr,hxu,or_self,iff_false] using
        (show ¬ G.Adj v _ from fun h => nxv h.symm)
    · simp [arv.symm]
    · simp [auv.symm]
    · simp [hrv.symm,huv.symm]
  have swap (a b : V) : commonNbrs G a b = commonNbrs G b a := by
    ext z
    simp [and_comm]
  have cXR : commonNbrs G x r = ∅ := by
    ext z
    simp [nX,nR]
  have cXU : commonNbrs G x u = {r} := by
    ext z
    simp [nX,nU]; aesop
  have cXV : commonNbrs G x v = {r} := by
    ext z
    simp [nX,nV]; aesop
  have cRU : commonNbrs G r u = {v} := by
    ext z
    simp only [mem_commonNbrs,nR,nU,Finset.mem_singleton]
    aesop
  have cRV : commonNbrs G r v = {u} := by
    ext z
    simp only [mem_commonNbrs,nR,nV,Finset.mem_singleton]
    aesop
  have cUV : commonNbrs G u v = {r} := by
    ext z
    simp only [mem_commonNbrs,nU,nV,Finset.mem_singleton]
    aesop
  have hno : ¬ TriangleEdge G x r := by
    rintro ⟨_,z,hxz,hrz⟩
    rw [nX] at hxz
    exact G.irrefl (hxz ▸ hrz)
  have hur : TriangleEdge G u r := ⟨aru.symm,v,auv,arv⟩
  have hvr : TriangleEdge G v r := ⟨arv.symm,u,auv.symm,aru⟩
  have hXR (a b : V) (hab : G.Adj a b)
      (hx : a=x ∨ a=r ∨ a=u ∨ a=v) (hy : b=x ∨ b=r ∨ b=u ∨ b=v) :
      (commonNbrs G a b).card ≤ 1 := by
    rcases hx with hA | hA | hA | hA <;> subst a <;>
      rcases hy with hB | hB | hB | hB <;> subst b
    all_goals first
      | exact False.elim (G.irrefl hab)
      | exact False.elim (nxu hab)
      | exact False.elim (nxu hab.symm)
      | exact False.elim (nxv hab)
      | exact False.elim (nxv hab.symm)
      | simp only [cXR,cRU,cRV,cUV,swap r x,swap u r,swap v r,swap v u,
          Finset.card_empty,Finset.card_singleton]; omega
  refine ⟨fun a b hab => hXR a b hab (hex a) (hex b), ?_⟩
  intro a b hab hn
  refine .inr ?_
  rcases hex a with hA | hA | hA | hA <;> subst a <;>
    rcases hex b with hB | hB | hB | hB <;> subst b
  all_goals first
    | exact False.elim (hab rfl)
    | exact False.elim (hn arx)
    | exact False.elim (hn arx.symm)
    | exact False.elim (hn aru)
    | exact False.elim (hn aru.symm)
    | exact False.elim (hn arv)
    | exact False.elim (hn arv.symm)
    | exact False.elim (hn auv)
    | exact False.elim (hn auv.symm)
    | rw [cXU]; exact ⟨by simp,fun z hz => (Finset.mem_singleton.mp hz).symm ▸
        Or.inr ⟨hno,hur⟩⟩
    | rw [cXV]; exact ⟨by simp,fun z hz => (Finset.mem_singleton.mp hz).symm ▸
        Or.inr ⟨hno,hvr⟩⟩
    | rw [swap _ _,cXU]; exact ⟨by simp,fun z hz => (Finset.mem_singleton.mp hz).symm ▸
        Or.inl ⟨hur,hno⟩⟩
    | rw [swap _ _,cXV]; exact ⟨by simp,fun z hz => (Finset.mem_singleton.mp hz).symm ▸
        Or.inl ⟨hvr,hno⟩⟩

theorem local_iff_paw_or_stronglyRegularTwo (hcard : 4 ≤ Fintype.card V) :
    Local G ↔ Paw G ∨ StronglyRegularTwo G :=
  ⟨classify_local G hcard, fun h => h.elim (paw_is_local G) (regular_is_local G)⟩


end Classification

end UniqueDiamond
