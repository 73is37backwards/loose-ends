module
public import problems.erdos_renyi_sos_sparse_diameter.lean.Defs
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace ERSGolden

open SimpleGraph Finset
open scoped BigOperators

/-- The actual graph with `m` clique hubs and `a` private leaves per hub. -/
abbrev PorcupineV (m a : ℕ) := Fin m ⊕ (Fin m × Fin a)

def pAdj {m a : ℕ} : PorcupineV m a → PorcupineV m a → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => j = i.1
  | .inr _, .inr _ => False

abbrev porcupine (m a : ℕ) : SimpleGraph (PorcupineV m a) where
  Adj := pAdj
  symm := ⟨by
    intro u v h
    rcases u with u | u <;> rcases v with v | v <;> simp only [pAdj] at h ⊢ <;> aesop⟩
  loopless := ⟨by intro u; rcases u with u | u <;> simp [pAdj]⟩

noncomputable instance (m a : ℕ) : DecidableRel (porcupine m a).Adj := Classical.decRel _

@[simp] theorem porcupine_card (m a : ℕ) :
    Fintype.card (PorcupineV m a) = m*(a+1) := by
  simp [PorcupineV, Nat.mul_add, add_comm]

private def leafEmb {m a : ℕ} (i : Fin m) : Fin a ↪ PorcupineV m a where
  toFun j := .inr (i,j)
  inj' := by intro j l h; simpa using h

/-- Each hub is adjacent to the other m−1 hubs and its a leaves. -/
theorem porcupine_hub_degree {m a : ℕ} (i : Fin m) :
    (porcupine m a).degree (.inl i) = m-1+a := by
  classical
  let A : Finset (PorcupineV m a) := (univ.erase i).map Function.Embedding.inl
  let B : Finset (PorcupineV m a) := univ.map (leafEmb i)
  have he : (porcupine m a).neighborFinset (.inl i) = A ∪ B := by
    ext v
    rcases v with v | v
    · simp [A,B,leafEmb,pAdj,ne_comm]
    · rcases v with ⟨j,l⟩
      simp [A,B,leafEmb,pAdj]
      change i=j ↔ ∃ z : Fin a, (Sum.inr (i,z) : PorcupineV m a) = .inr (j,l)
      simp
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨j,_,hj⟩ := mem_map.mp hvA
    obtain ⟨l,_,hl⟩ := mem_map.mp hvB
    have hh := hj.trans hl.symm
    change (Sum.inl j : PorcupineV m a) = .inr (i,l) at hh
    cases hh
  rw [← card_neighborFinset_eq_degree, he, card_union_of_disjoint hd]
  simp [A,B,card_erase_of_mem]

/-- Every leaf has exactly one neighbor, its own hub. -/
theorem porcupine_leaf_degree {m a : ℕ} (i : Fin m × Fin a) :
    (porcupine m a).degree (.inr i) = 1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨.inl i.1, rfl, ?_⟩
  intro v hv
  rcases v with v | v <;> simp only [pAdj] at hv
  exact congrArg Sum.inl hv

theorem porcupine_degree_exact (m a : ℕ) (hm : 2 ≤ m) :
    degreeBound (porcupine m a) (m-1+a) ∧
      ∃ v, (porcupine m a).degree v = m-1+a := by
  constructor
  · intro v
    rcases v with v | v
    · rw [porcupine_hub_degree]
    · rw [porcupine_leaf_degree]; omega
  · exact ⟨.inl ⟨0,by omega⟩, porcupine_hub_degree _⟩

/-- Exact edge count (doubled, to avoid natural division). -/
theorem porcupine_twice_edges (m a : ℕ) :
    2*edgeCount (porcupine m a) = m*(m-1)+2*m*a := by
  classical
  unfold edgeCount
  rw [← (porcupine m a).sum_degrees_eq_twice_card_edges]
  simp only [Fintype.sum_sum_type, porcupine_hub_degree, porcupine_leaf_degree,
    sum_const, card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, mul_one]
  norm_num
  rw [Nat.mul_add]
  ring

private abbrev parent {m a : ℕ} : PorcupineV m a → Fin m
  | .inl i => i
  | .inr i => i.1

private theorem stub {m a : ℕ} (v : PorcupineV m a) :
    ∃ p : (porcupine m a).Walk v (.inl (parent v)), p.length ≤ 1 := by
  rcases v with v | v
  · exact ⟨.nil, Nat.zero_le _⟩
  · have h : (porcupine m a).Adj (.inr v) (.inl v.1) := rfl
    exact ⟨.cons h .nil, Nat.le_refl 1⟩

private theorem hub_walk {m a : ℕ} (i j : Fin m) :
    ∃ p : (porcupine m a).Walk (.inl i) (.inl j), p.length ≤ 1 := by
  by_cases h : i=j
  · subst j; exact ⟨.nil, Nat.zero_le _⟩
  · have h' : (porcupine m a).Adj (.inl i) (.inl j) := h
    exact ⟨.cons h' .nil, Nat.le_refl 1⟩

/-- Every pair is at distance at most three. -/
theorem porcupine_diameter_upper (m a : ℕ) : diameterBound (porcupine m a) 3 := by
  intro u v
  obtain ⟨pu,hu⟩ := stub u
  obtain ⟨pv,hv⟩ := stub v
  obtain ⟨ph,hh⟩ := hub_walk (parent u) (parent v)
  refine ⟨(pu.append ph).append pv.reverse, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  omega

private theorem leaf_neighbor_eq {m a : ℕ} (i : Fin m × Fin a) {v : PorcupineV m a}
    (h : (porcupine m a).Adj (.inr i) v) : v = .inl i.1 := by
  rcases v with v | v <;> simp only [pAdj] at h
  exact congrArg Sum.inl h

private theorem leaves_no_short {m a : ℕ} (i j : Fin m) (hij : i≠j) (l t : Fin a)
    (p : (porcupine m a).Walk (.inr (i,l)) (.inr (j,t))) : 2 < p.length := by
  have hne : (Sum.inr (i,l) : PorcupineV m a) ≠ .inr (j,t) := by
    intro h
    exact hij (congrArg Prod.fst (Sum.inr.inj h))
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h p =>
    have he := leaf_neighbor_eq (i,l) h
    subst w
    cases p with
    | @cons _ w _ h p =>
      simp only [Walk.length_cons]
      by_contra hn
      have hp : p.length=0 := by omega
      have he := Walk.eq_of_length_eq_zero hp
      subst w
      exact hij h

/-- Two leaves attached to distinct hubs have distance exactly three. -/
theorem porcupine_diameter_exact (m a : ℕ) (hm : 2≤m) (ha : 1≤a) :
    diameterBound (porcupine m a) 3 ∧ ¬diameterBound (porcupine m a) 2 := by
  refine ⟨porcupine_diameter_upper m a, ?_⟩
  intro h
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let l : Fin a := ⟨0,by omega⟩
  have hij : i≠j := by intro hi; have := congrArg Fin.val hi; contradiction
  obtain ⟨p,hp⟩ := h (.inr (i,l)) (.inr (j,l))
  exact (not_lt_of_ge hp) (leaves_no_short i j hij l l p)

end ERSGolden
