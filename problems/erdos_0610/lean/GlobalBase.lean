module

public import problems.erdos_0610.lean.Definitions
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Safe sets contain no inclusion-maximal clique of order at least two. -/
def SafeGlobal (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C, MaxLocalClique G univ C → 2 ≤ C.card → ¬ C ⊆ S

def globalFamily (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact (univ : Finset V).powerset.filter (SafeGlobal G)

def hood (G : SimpleGraph V) (v : V) := neighbors G univ v

def exterior (G : SimpleGraph V) (v : V) := univ \ insert v (hood G v)

def extOf (G : SimpleGraph V) (v : V) (X : Finset V) := X \ insert v (hood G v)

def outsideFamily (G : SimpleGraph V) (v : V) : Finset (Finset V) := by
  classical exact (exterior G v).powerset.filter (SafeGlobal G)

def fiberFamily (G : SimpleGraph V) (v : V) (W : Finset V) : Finset (Finset V) := by
  classical exact (hood G v).powerset.filter (fun A => SafeGlobal G (W∪A))

omit [DecidableEq V] in
@[simp] theorem mem_globalFamily {G : SimpleGraph V} {A : Finset V} : A∈globalFamily G ↔ SafeGlobal G A := by
  classical simp [globalFamily]
omit [DecidableEq V] in
@[simp] theorem mem_hood {G : SimpleGraph V} {v x : V} : x∈hood G v ↔ G.Adj v x := by simp [hood]
omit [DecidableEq V] in
@[simp] theorem self_not_hood (G : SimpleGraph V) (v : V) : v∉hood G v := by simp [hood]
@[simp] theorem mem_exterior {G : SimpleGraph V} {v x : V} : x∈exterior G v ↔ x≠v ∧ ¬G.Adj v x := by
  simp [exterior,not_or]
@[simp] theorem mem_extOf {G : SimpleGraph V} {v x : V} {X : Finset V} : x∈extOf G v X ↔ x∈X ∧ x≠v ∧ ¬G.Adj v x := by
  simp [extOf,not_or]
@[simp] theorem mem_outsideFamily {G : SimpleGraph V} {v : V} {W : Finset V} : W∈outsideFamily G v ↔ W⊆exterior G v ∧ SafeGlobal G W := by
  classical simp [outsideFamily]
@[simp] theorem mem_fiberFamily {G : SimpleGraph V} {v : V} {W A : Finset V} : A∈fiberFamily G v W ↔ A⊆hood G v ∧ SafeGlobal G (W∪A) := by
  classical simp [fiberFamily]

omit [DecidableEq V] in
theorem SafeGlobal.mono {G : SimpleGraph V} {A B : Finset V} (h : SafeGlobal G B) (hAB : A⊆B) : SafeGlobal G A :=
  fun C hC hc hCA => h C hC hc (hCA.trans hAB)

omit [DecidableEq V] in
theorem safeGlobal_empty (G : SimpleGraph V) : SafeGlobal G ∅ := by
  intro C hC hc hsub
  have hle : C.card ≤ 0 := by simpa using card_le_card hsub
  omega

theorem safeGlobal_hood (G : SimpleGraph V) (v : V) : SafeGlobal G (hood G v) := by
  intro C hC _ hsub
  have hv : v∉C := fun h => self_not_hood G v (hsub h)
  have hcl : Clique G (insert v C) := by
    intro x hx y hy hne
    simp only [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · contradiction
    · exact mem_hood.mp (hsub hy)
    · exact (G.adj_comm _ _).mp (mem_hood.mp (hsub hx))
    · exact hC.2.2.1 x hx y hy hne
  have he := hC.2.2.2 (insert v C) (subset_univ _) (subset_insert _ _) hcl
  exact hv (he ▸ mem_insert_self _ _)

/-- Local maximal cliques inside the open neighborhood correspond exactly to
    global maximal cliques containing the vertex (with ≥2 vertices). -/
theorem maxLocal_insert (G : SimpleGraph V) (v : V) {C : Finset V}
    (hc : MaxLocalClique G (hood G v) C) : MaxLocalClique G univ (insert v C) ∧ 2≤(insert v C).card := by
  have hv : v∉C := fun h => self_not_hood G v (hc.2.1 h)
  have hcl : Clique G (insert v C) := by
    intro x hx y hy hne
    simp only [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · contradiction
    · exact mem_hood.mp (hc.2.1 hy)
    · exact (G.adj_comm _ _).mp (mem_hood.mp (hc.2.1 hx))
    · exact hc.2.2.1 x hx y hy hne
  refine ⟨⟨⟨v,mem_insert_self _ _⟩,subset_univ _,hcl,?_⟩,?_⟩
  · intro T _ hsub hT
    have hvT := hsub (mem_insert_self v C)
    have he : T.erase v ⊆ hood G v := by
      intro x hx
      exact mem_hood.mpr (hT v hvT x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm)
    have hCe : C ⊆ T.erase v := by
      intro x hx
      exact mem_erase.mpr ⟨fun h=>hv (h ▸ hx),hsub (mem_insert_of_mem hx)⟩
    have HE := hc.2.2.2 (T.erase v) he hCe (hT.mono (erase_subset _ _))
    calc T = insert v (T.erase v) := (insert_erase hvT).symm
         _ = insert v C := by rw [HE]
  · rw [card_insert_of_notMem hv]
    have := card_pos.mpr hc.1
    omega

theorem maxGlobal_erase (G : SimpleGraph V) (v : V) {C : Finset V}
    (hc : MaxLocalClique G univ C) (h2 : 2≤C.card) (hv : v∈C) : MaxLocalClique G (hood G v) (C.erase v) := by
  have he : C.erase v ⊆ hood G v := by
    intro x hx
    exact mem_hood.mpr (hc.2.2.1 v hv x (mem_of_mem_erase hx) (ne_of_mem_erase hx).symm)
  refine ⟨card_pos.mp (by rw [card_erase_of_mem hv]; omega),he,hc.2.2.1.mono (erase_subset _ _),?_⟩
  intro T hTR hsub hT
  have hvT : v∉T := fun h => self_not_hood G v (hTR h)
  have hcl : Clique G (insert v T) := by
    intro x hx y hy hne
    simp only [mem_insert] at hx hy
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · contradiction
    · exact mem_hood.mp (hTR hy)
    · exact (G.adj_comm _ _).mp (mem_hood.mp (hTR hx))
    · exact hT x hx y hy hne
  have hs : C ⊆ insert v T := by
    rw [←insert_erase hv]
    exact insert_subset_insert v hsub
  have H := hc.2.2.2 (insert v T) (subset_univ _) hs hcl
  exact (erase_insert hvT).symm.trans (congrArg (fun U : Finset V=>U.erase v) H)

theorem exterior_anticomplete {G : SimpleGraph V} {v : V} {W : Finset V} (hW : W⊆exterior G v) :
    v∉W ∧ Disjoint W (hood G v) := by
  refine ⟨fun h=> (mem_exterior.mp (hW h)).1 rfl,Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (mem_exterior.mp (hW hx)).2 (mem_hood.mp hy)

theorem fiber_insert_iff (G : SimpleGraph V) (v : V) {W A : Finset V}
    (hW : W⊆exterior G v) (hA : A⊆hood G v) :
    SafeGlobal G (insert v (W∪A)) ↔ A∈safeFamily G (hood G v) (fiberFamily G v W) := by
  classical
  have hv : v∉W∪A := by simp [exterior_anticomplete hW |>.1,show v∉A from fun h=>self_not_hood G v (hA h)]
  rw [mem_safeFamily,mem_fiberFamily]
  constructor
  · intro h
    refine ⟨⟨hA,h.mono (subset_insert _ _)⟩,?_⟩
    intro C hc hcA
    obtain ⟨hC,h2⟩ := maxLocal_insert G v hc
    apply h _ hC h2
    exact insert_subset_insert v (hcA.trans subset_union_right)
  · rintro ⟨⟨_,hs⟩,hL⟩ C hC h2 hsub
    by_cases hvC : v∈C
    · have hloc := maxGlobal_erase G v hC h2 hvC
      apply hL _ hloc
      intro x hx
      have hxC := mem_of_mem_erase hx
      have h := hsub hxC
      rw [mem_insert] at h
      rcases h with h|h
      · exact False.elim ((ne_of_mem_erase hx) h)
      rw [mem_union] at h
      rcases h with h|h
      · exact False.elim ((mem_exterior.mp (hW h)).2 (mem_hood.mp (hloc.2.1 hx)))
      · exact h
    · apply hs _ hC h2
      intro x hx
      rcases mem_insert.mp (hsub hx) with h|h
      · exact False.elim (hvC (h ▸ hx))
      · exact h

/-- The exterior-conditioned family is hereditary and its minimal forbidden
    subsets are cliques; this is precisely the closure hypothesis of the local theorem. -/
theorem exterior_constraint (G : SimpleGraph V) (v : V) {W : Finset V} (hW : W∈outsideFamily G v) :
    CliqueConstraint G (hood G v) (fiberFamily G v W) := by
  have hw := mem_outsideFamily.mp hW
  refine ⟨?_,?_,?_,?_⟩
  · simp [hw.2]
  · intro A h; exact (mem_fiberFamily.mp h).1
  · intro A h B hb
    have ha := mem_fiberFamily.mp h
    exact mem_fiberFamily.mpr ⟨hb.trans ha.1,ha.2.mono (union_subset_union (subset_refl _) hb)⟩
  · intro A ha hyp
    apply mem_fiberFamily.mpr
    refine ⟨ha,?_⟩
    intro C hc h2 hsub
    let B := C∩A
    have hb : B⊆A := inter_subset_right
    have hcl : Clique G B := hc.2.2.1.mono inter_subset_left
    have hB := (mem_fiberFamily.mp (hyp B hb hcl)).2
    apply hB C hc h2
    intro x hx
    have H := mem_union.mp (hsub hx)
    rcases H with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,h⟩)

theorem extOf_mem (G : SimpleGraph V) (v : V) {X : Finset V} (hX : X∈globalFamily G) :
    extOf G v X∈outsideFamily G v := by
  apply mem_outsideFamily.mpr
  refine ⟨fun x hx=>mem_exterior.mpr (mem_extOf.mp hx).2,(mem_globalFamily.mp hX).mono sdiff_subset⟩



def absentFiber (G : SimpleGraph V) (v : V) (W : Finset V) : Finset (Finset V) := by
  classical exact (globalFamily G).filter (fun X => extOf G v X = W ∧ v∉X)

def presentFiber (G : SimpleGraph V) (v : V) (W : Finset V) : Finset (Finset V) := by
  classical exact (globalFamily G).filter (fun X => extOf G v X = W ∧ v∈X)

@[simp] theorem mem_absentFiber {G : SimpleGraph V} {v : V} {W X : Finset V} :
    X∈absentFiber G v W ↔ SafeGlobal G X ∧ extOf G v X=W ∧ v∉X := by classical simp [absentFiber]
@[simp] theorem mem_presentFiber {G : SimpleGraph V} {v : V} {W X : Finset V} :
    X∈presentFiber G v W ↔ SafeGlobal G X ∧ extOf G v X=W ∧ v∈X := by classical simp [presentFiber]

theorem extOf_union (G : SimpleGraph V) (v : V) {W A : Finset V}
    (hW : W⊆exterior G v) (hA : A⊆hood G v) : extOf G v (W∪A)=W := by
  ext x
  simp only [mem_extOf,mem_union]
  constructor
  · rintro ⟨h|h,_,hn⟩
    · exact h
    · exact False.elim (hn (mem_hood.mp (hA h)))
  · intro h
    exact ⟨Or.inl h,mem_exterior.mp (hW h)⟩

theorem extOf_insert (G : SimpleGraph V) (v : V) (X : Finset V) : extOf G v (insert v X)=extOf G v X := by
  ext x; simp only [mem_extOf,mem_insert]; tauto

theorem neighbors_union (G : SimpleGraph V) (v : V) {W A : Finset V}
    (hW : W⊆exterior G v) (hA : A⊆hood G v) : neighbors G (W∪A) v=A := by
  ext x; simp only [mem_neighbors,mem_union]
  constructor
  · rintro ⟨h|h,hn⟩
    · exact False.elim ((mem_exterior.mp (hW h)).2 hn)
    · exact h
  · intro h; exact ⟨Or.inr h,mem_hood.mp (hA h)⟩

omit [Fintype V] in
theorem neighbors_insert_self (G : SimpleGraph V) (v : V) (X : Finset V) :
    neighbors G (insert v X) v=neighbors G X v := by
  ext x; simp only [mem_neighbors,mem_insert]
  constructor
  · rintro ⟨rfl|h,ha⟩
    · exact False.elim (G.irrefl ha)
    · exact ⟨h,ha⟩
  · rintro ⟨h,ha⟩; exact ⟨Or.inr h,ha⟩

omit [DecidableEq V] in
theorem neighbors_subset_hood (G : SimpleGraph V) (v : V) (X : Finset V) : neighbors G X v⊆hood G v :=
  fun _ h=>mem_hood.mpr (mem_neighbors.mp h).2

theorem reconstruct_absent (G : SimpleGraph V) (v : V) {X : Finset V} (hv : v∉X) :
    extOf G v X ∪ neighbors G X v=X := by
  ext x; simp only [mem_union,mem_extOf,mem_neighbors]
  by_cases he : x=v
  · subst x; simp [hv]
  · by_cases ha : G.Adj v x <;> simp [he,ha]

theorem reconstruct_present (G : SimpleGraph V) (v : V) {X : Finset V} (hv : v∈X) :
    insert v (extOf G v X ∪ neighbors G X v)=X := by
  ext x; simp only [mem_insert,mem_union,mem_extOf,mem_neighbors]
  by_cases he : x=v
  · subst x; simp [hv]
  · by_cases ha : G.Adj v x <;> simp [he,ha]

/-- Exact, mutually inverse encodings of the absent and present conditional fibers. -/
theorem sum_absent_fiber {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (v : V) {W : Finset V}
    (hW : W⊆exterior G v) (f : Finset V → M) :
    (∑ A∈fiberFamily G v W, f (W∪A))=∑ X∈absentFiber G v W, f X := by
  classical
  refine sum_bij' (fun A _=>W∪A) (fun X _=>neighbors G X v) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have H := mem_fiberFamily.mp hA
    exact mem_absentFiber.mpr ⟨H.2,extOf_union G v hW H.1,by simp [exterior_anticomplete hW |>.1,show v∉A from fun h=>self_not_hood G v (H.1 h)]⟩
  · intro X hX
    have H := mem_absentFiber.mp hX
    have he := reconstruct_absent G v H.2.2
    rw [H.2.1] at he
    refine mem_fiberFamily.mpr ⟨neighbors_subset_hood G v X,?_⟩
    rw [he]; exact H.1
  · intro A hA
    exact neighbors_union G v hW (mem_fiberFamily.mp hA).1
  · intro X hX
    have H := mem_absentFiber.mp hX
    have he := reconstruct_absent G v H.2.2
    rwa [H.2.1] at he
  · intro A _; rfl

theorem sum_present_fiber {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (v : V) {W : Finset V}
    (hW : W⊆exterior G v) (f : Finset V → M) :
    (∑ A∈safeFamily G (hood G v) (fiberFamily G v W), f (insert v (W∪A)))=∑ X∈presentFiber G v W, f X := by
  classical
  refine sum_bij' (fun A _=>insert v (W∪A)) (fun X _=>neighbors G X v) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have Ha := (mem_fiberFamily.mp (mem_safeFamily.mp hA).1).1
    exact mem_presentFiber.mpr ⟨(fiber_insert_iff G v hW Ha).mpr hA,by rw [extOf_insert,extOf_union G v hW Ha],mem_insert_self _ _⟩
  · intro X hX
    have H := mem_presentFiber.mp hX
    have he := reconstruct_present G v H.2.2
    rw [H.2.1] at he
    apply (fiber_insert_iff G v hW (neighbors_subset_hood G v X)).mp
    rw [he]; exact H.1
  · intro A hA
    rw [neighbors_insert_self,neighbors_union G v hW (mem_fiberFamily.mp (mem_safeFamily.mp hA).1).1]
  · intro X hX
    have H := mem_presentFiber.mp hX
    have he := reconstruct_present G v H.2.2
    rwa [H.2.1] at he
  · intro A _; rfl

theorem sum_fibers {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (v : V) {W : Finset V}
    (f : Finset V → M) :
    (∑ X∈absentFiber G v W, f X)+(∑ X∈presentFiber G v W, f X)=
      ∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W), f X := by
  classical
  have ha : absentFiber G v W = ((globalFamily G).filter (fun X=>extOf G v X=W)).filter (fun X=>v∉X) := by
    ext X; simp only [mem_absentFiber,mem_filter,mem_globalFamily]; tauto
  have hp : presentFiber G v W = ((globalFamily G).filter (fun X=>extOf G v X=W)).filter (fun X=>v∈X) := by
    ext X; simp only [mem_presentFiber,mem_filter,mem_globalFamily]; tauto
  rw [ha,hp,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _



def globalWeight (G : SimpleGraph V) (D : ℝ) (X : Finset V) : ℝ := weight G D (fun _=>1) X

def localFactor (G : SimpleGraph V) (D : ℝ) (W : Finset V) (x : V) : ℝ :=
  (1/D)^(2*(neighbors G W x).card)

omit [DecidableEq V] [Fintype V] in
theorem localFactor_pos_le_one (G : SimpleGraph V) (D : ℝ) (hD : 1≤D) (W : Finset V) (x : V) :
    0<localFactor G D W x ∧ localFactor G D W x≤1 := by
  have hd : 0<1/D := by positivity
  exact ⟨pow_pos hd _,pow_le_one₀ hd.le ((div_le_one (by linarith)).mpr hD)⟩

omit [Fintype V] in
theorem globalWeight_union (G : SimpleGraph V) (D : ℝ) {W A : Finset V} (h : Disjoint W A) :
    globalWeight G D (W∪A)=globalWeight G D W*weight G D (localFactor G D W) A := by
  rw [globalWeight,weight_union_disjoint G D _ W A h]
  unfold globalWeight weight localFactor
  simp only [prod_const_one,one_mul,prod_pow_eq_pow_sum,←Finset.mul_sum]
  ring

theorem globalWeight_insert (G : SimpleGraph V) (v : V) (D : ℝ) {W A : Finset V}
    (hW : W⊆exterior G v) (hA : A⊆hood G v) :
    globalWeight G D (insert v (W∪A))=globalWeight G D W*weight G D (localFactor G D W) A*(1/D)^(2*A.card) := by
  have hd : Disjoint W A := (exterior_anticomplete hW).2.mono_right hA
  have hv : v∉W∪A := by simp [exterior_anticomplete hW |>.1,show v∉A from fun h=>self_not_hood G v (hA h)]
  have he : insert v (W∪A)=(W∪A)∪{v} := by ext x; simp
  have H : Disjoint (W∪A) {v} := Finset.disjoint_singleton_right.mpr hv
  have hsing : globalWeight G D ({v}:Finset V)=1 := by
    have H : neighbors G ({v}:Finset V) v=∅ := by ext x; simp; intro h; subst x; exact G.irrefl
    simp [globalWeight,weight,edgeCount,H]
  rw [he,globalWeight,weight_union_disjoint G D _ _ _ H,←globalWeight,←globalWeight,hsing,mul_one,sum_singleton,
    neighbors_union G v hW hA,globalWeight_union G D hd]

/-- A general exact weighted-sum identity for an exterior fiber, split according to
    absence or presence of the chosen vertex. No probability conditioning is assumed. -/
theorem weighted_fiber (G : SimpleGraph V) (v : V) (D : ℝ) {W : Finset V} (hW : W⊆exterior G v)
    (f₀ f₁ : Finset V → ℝ) :
    (∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),
      globalWeight G D X*(if v∈X then f₁ (neighbors G X v) else f₀ (neighbors G X v))) =
      globalWeight G D W * ((∑ A∈fiberFamily G v W, weight G D (localFactor G D W) A*f₀ A)+
      (∑ A∈safeFamily G (hood G v) (fiberFamily G v W), weight G D (localFactor G D W) A*(1/D)^(2*A.card)*f₁ A)) := by
  classical
  let F := fun X : Finset V=>globalWeight G D X*(if v∈X then f₁ (neighbors G X v) else f₀ (neighbors G X v))
  change (∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W), F X)=_
  rw [←sum_fibers G v F,←sum_absent_fiber G v hW F,←sum_present_fiber G v hW F,mul_add]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    have Ha := (mem_fiberFamily.mp hA).1
    have hv : v∉W∪A := by simp [exterior_anticomplete hW |>.1,show v∉A from fun h=>self_not_hood G v (Ha h)]
    dsimp [F]
    rw [ite_eq_right hv,neighbors_union G v hW Ha,globalWeight_union G D ((exterior_anticomplete hW).2.mono_right Ha),mul_assoc]
  · rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    have Ha := (mem_fiberFamily.mp (mem_safeFamily.mp hA).1).1
    dsimp [F]
    rw [ite_eq_left (mem_insert_self _ _),neighbors_insert_self,neighbors_union G v hW Ha,globalWeight_insert G v D hW Ha]
    ring

end Clique610
