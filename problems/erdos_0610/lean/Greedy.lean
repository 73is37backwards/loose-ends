module

public import problems.erdos_0610.lean.GlobalBase

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The maximum size of a safe vertex set. -/
def maxSafeCard (G : SimpleGraph V) : ℕ := (globalFamily G).sup Finset.card

/-- The maximum degree, as a finite maximum, including the empty graph. -/
def maxDeg (G : SimpleGraph V) : ℕ := (univ:Finset V).sup (fun x=>(hood G x).card)

omit [DecidableEq V] in
theorem card_le_maxSafeCard {G : SimpleGraph V} {X : Finset V} (hX : SafeGlobal G X) : X.card≤maxSafeCard G :=
  le_sup (mem_globalFamily.mpr hX)

omit [DecidableEq V] in
theorem maxSafeCard_attained (G : SimpleGraph V) : ∃ X : Finset V, SafeGlobal G X ∧ X.card=maxSafeCard G := by
  obtain ⟨X,hX,he⟩:=exists_mem_eq_sup (globalFamily G) ⟨∅,mem_globalFamily.mpr (safeGlobal_empty G)⟩ Finset.card
  exact ⟨X,mem_globalFamily.mp hX,he.symm⟩

omit [DecidableEq V] in
theorem hood_le_maxDeg (G : SimpleGraph V) (v : V) : (hood G v).card≤maxDeg G := by
  unfold maxDeg
  exact Finset.le_sup (f:=fun x=>(hood G x).card) (mem_univ v)

omit [DecidableEq V] in
theorem maxDeg_le_card (G : SimpleGraph V) : maxDeg G≤Fintype.card V := by
  unfold maxDeg
  exact Finset.sup_le (fun _ _=>card_le_univ _)

omit [DecidableEq V] in
theorem maxDeg_le_maxSafeCard (G : SimpleGraph V) : maxDeg G≤maxSafeCard G := by
  classical
  unfold maxDeg
  exact Finset.sup_le (fun v _=>card_le_maxSafeCard (safeGlobal_hood G v))

/-- No two distinct vertices of an independent set are adjacent. -/
def Independent (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ x∈I, ∀ y∈I, x≠y → ¬G.Adj x y

omit [DecidableEq V] in
theorem independent_safe {G : SimpleGraph V} {I : Finset V} (hI : Independent G I) : SafeGlobal G I := by
  intro C hc h2 hsub
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<C.card by omega)
  classical
  have hpos : 0<(C.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩:=card_pos.mp hpos
  have hyc := mem_of_mem_erase hy
  have hne := ne_of_mem_erase hy
  exact hI x (hsub hx) y (hsub hyc) hne.symm (hc.2.2.1 x hx y hyc hne.symm)

/-- A maximum independent set covers the graph by its closed neighborhoods. -/
theorem independent_card_bound (G : SimpleGraph V) (d : ℕ) (hdeg : ∀ v,(hood G v).card≤d) :
    ∃ I : Finset V, Independent G I ∧ Fintype.card V≤(d+1)*I.card := by
  classical
  let F := (univ : Finset V).powerset.filter (Independent G)
  have he : ∅∈F := by simp [F,Independent]
  obtain ⟨I,hI,hmax⟩:=exists_max_image F Finset.card ⟨∅,he⟩
  have hi : Independent G I := (mem_filter.mp hI).2
  have cover : I.biUnion (fun x=>insert x (hood G x)) = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra hv
    have hvI : v∉I := fun h=>hv (mem_biUnion.mpr ⟨v,h,mem_insert_self _ _⟩)
    have hvA (x : V) (hx : x∈I) : ¬G.Adj x v :=
      fun h=>hv (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_hood.mpr h)⟩)
    have hind : Independent G (insert v I) := by
      intro x hx y hy hne
      simp only [mem_insert] at hx hy
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · contradiction
      · exact fun h => hvA _ hy ((G.adj_comm _ _).mp h)
      · exact hvA _ hx
      · exact hi x hx y hy hne
    have hmem : insert v I∈F := by simp [F,hind]
    have H := hmax (insert v I) hmem
    rw [card_insert_of_notMem hvI] at H
    omega
  refine ⟨I,hi,?_⟩
  calc
    Fintype.card V = (I.biUnion (fun x=>insert x (hood G x))).card := by rw [cover,card_univ]
    _ ≤ ∑ x∈I,(insert x (hood G x)).card := card_biUnion_le
    _ ≤ ∑ _x∈I,(d+1) := sum_le_sum (fun x _=>by rw [card_insert_of_notMem (self_not_hood G x)]; exact Nat.add_le_add_right (hdeg x) _)
    _ = _ := by simp [Nat.mul_comm]

theorem card_le_maxSafeCard_mul_deg (G : SimpleGraph V) (d : ℕ) (hdeg : ∀ v,(hood G v).card≤d) :
    Fintype.card V≤(d+1)*maxSafeCard G := by
  obtain ⟨I,hi,hbound⟩:=independent_card_bound G d hdeg
  exact hbound.trans (Nat.mul_le_mul_left _ (card_le_maxSafeCard (independent_safe hi)))

end Clique610

#print axioms Clique610.maxDeg_le_maxSafeCard
#print axioms Clique610.card_le_maxSafeCard_mul_deg
