module
public import problems.erdos_renyi_sos_diameter_four.lean.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace ERSDiameterFour

open SimpleGraph
open scoped BigOperators

noncomputable section

/-- Three hubs, k+2 middle vertices, k groups of k−2 leaves, and k−3 extra leaves. -/
abbrev UV (k : ℕ) := Fin 3 ⊕ (Fin (k+2) ⊕ ((Fin k × Fin (k-2)) ⊕ Fin (k-3)))

private def miss {k : ℕ} (i : Fin (k+2)) : Fin 3 :=
  if i.val < 4 then 0 else if i.val < 7 then 1 else 2

private def uAdj {k : ℕ} : UV k → UV k → Prop
  | .inl a, .inl b => a ≠ b ∧ (a = 0 ∨ b = 0)
  | .inl a, .inr (.inl b) => a ≠ miss b
  | .inr (.inl a), .inl b => b ≠ miss a
  | .inr (.inl a), .inr (.inr (.inl b)) => a.val = b.1.val
  | .inr (.inr (.inl a)), .inr (.inl b) => b.val = a.1.val
  | .inr (.inl a), .inr (.inr (.inr _)) => a.val = k
  | .inr (.inr (.inr _)), .inr (.inl b) => b.val = k
  | _, _ => False

private abbrev ug (k : ℕ) : SimpleGraph (UV k) where
  Adj := uAdj
  symm := ⟨by
    intro a b h
    rcases a with a | (a | (a | a)) <;>
      rcases b with b | (b | (b | b)) <;> simp only [uAdj] at h ⊢ <;> aesop⟩
  loopless := ⟨by
    intro a
    rcases a with a | (a | (a | a)) <;> simp [uAdj]⟩

private noncomputable instance (k : ℕ) : DecidableRel (@uAdj k) := Classical.decRel _
private noncomputable instance (k : ℕ) : DecidableRel (ug k).Adj := Classical.decRel _

private theorem uv_card (k : ℕ) (hk : 8 ≤ k) : Fintype.card (UV k) = k^2+2 := by
  simp only [UV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, pow_two]
  have hm : k*(k-2)+2*k=k*k := by
    rw [Nat.mul_comm 2 k, ← Nat.mul_add]
    congr 1
    omega
  omega

private def ind (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

private theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = (if p then 1 else 0) := by
  by_cases h : p <;> simp [ind,h]

@[simp] private theorem ind_false : ind False = 0 := by simp [ind]

private theorem deg_sum (k : ℕ) (a : UV k) : (ug k).degree a =
    (∑ b : Fin 3, ind (uAdj a (.inl b))) +
    ((∑ b : Fin (k+2), ind (uAdj a (.inr (.inl b)))) +
    ((∑ b : Fin k × Fin (k-2), ind (uAdj a (.inr (.inr (.inl b))))) +
    (∑ b : Fin (k-3), ind (uAdj a (.inr (.inr (.inr b))))))) := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  have he : (∑ b : UV k, if (ug k).Adj a b then 1 else 0 : ℕ) =
      ∑ b : UV k, ind (uAdj a b) := by
    apply Finset.sum_congr rfl
    intro b _
    exact (ind_eq_ite ((ug k).Adj a b)).symm
  rw [he]
  simp only [Fintype.sum_sum_type]

private theorem card_lt (n t : ℕ) (h : t ≤ n) :
    (∑ i : Fin n, if i.val < t then 1 else 0) = t := by
  classical
  rw [← Finset.card_filter, Fin.card_filter_val_lt, min_eq_right h]

private theorem card_ge (n t : ℕ) (h : t ≤ n) :
    (∑ i : Fin n, if t ≤ i.val then 1 else 0) = n-t := by
  classical
  rw [← Finset.card_filter]
  have he := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => i.val < t)
  simp only [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right h,
    not_lt] at he
  omega

private theorem hub_mid_sum (k : ℕ) (hk : 8 ≤ k) (a : Fin 3) :
    (∑ i : Fin (k+2), if a ≠ miss i then 1 else 0) =
      if a = 0 then k-2 else if a = 1 then k-1 else 7 := by
  classical
  fin_cases a
  · change (∑ i : Fin (k+2), if (0 : Fin 3) ≠ miss i then 1 else 0) = k-2
    have hh : ∀ i : Fin (k+2), (0 : Fin 3) ≠ miss i ↔ 4 ≤ i.val := by
      intro i
      by_cases h4 : i.val < 4
      · have hn : ¬4 ≤ i.val := by omega
        simp [miss,h4,hn]
      · have hn : 4 ≤ i.val := by omega
        by_cases h7 : i.val < 7 <;> simp [miss,h4,h7,hn]
    simp_rw [hh]
    rw [card_ge (k+2) 4 (by omega)]
    omega
  · change (∑ i : Fin (k+2), if (1 : Fin 3) ≠ miss i then 1 else 0) = k-1
    have hh : ∀ i : Fin (k+2), (1 : Fin 3) ≠ miss i ↔ i.val < 4 ∨ 7 ≤ i.val := by
      intro i
      by_cases h4 : i.val < 4
      · simp [miss,h4]
      · by_cases h7 : i.val < 7
        · have hn : ¬7 ≤ i.val := by omega
          simp [miss,h4,h7,hn]
        · have hn : 7 ≤ i.val := by omega
          simp [miss,h4,h7,hn]
    have hs : ∀ i : Fin (k+2), (if i.val < 4 ∨ 7 ≤ i.val then 1 else 0 : ℕ) =
        (if i.val < 4 then 1 else 0) + (if 7 ≤ i.val then 1 else 0) := by
      intro i
      by_cases h4 : i.val < 4
      · have hn : ¬7 ≤ i.val := by omega
        simp [h4,hn]
      · by_cases h7 : 7 ≤ i.val <;> simp [h4,h7]
    simp_rw [hh,hs, Finset.sum_add_distrib, card_lt (k+2) 4 (by omega),
      card_ge (k+2) 7 (by omega)]
    omega
  · change (∑ i : Fin (k+2), if (2 : Fin 3) ≠ miss i then 1 else 0) = 7
    have hh : ∀ i : Fin (k+2), (2 : Fin 3) ≠ miss i ↔ i.val < 7 := by
      intro i
      by_cases h4 : i.val < 4
      · have h7 : i.val < 7 := by omega
        simp [miss,h4,h7]
      · by_cases h7 : i.val < 7 <;> simp [miss,h4,h7]
    simp_rw [hh]
    exact card_lt (k+2) 7 (by omega)

private theorem hub_degree (k : ℕ) (hk : 8 ≤ k) (a : Fin 3) :
    (ug k).degree (.inl a) = if a = 2 then 8 else k := by
  classical
  rw [deg_sum]
  simp only [uAdj, ind_false, Finset.sum_const_zero, add_zero]
  have hmid : (∑ i : Fin (k+2), ind (a ≠ miss i)) =
      if a = 0 then k-2 else if a = 1 then k-1 else 7 := by
    calc
      _ = ∑ i : Fin (k+2), if a ≠ miss i then 1 else 0 :=
        Finset.sum_congr rfl (fun i _ => ind_eq_ite _)
      _ = _ := hub_mid_sum k hk a
  rw [hmid,Fin.sum_univ_three]
  have ha : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2 := by decide
  rcases ha a with rfl | rfl | rfl <;> norm_num [ind] <;> omega

private theorem mid_hub_sum {k : ℕ} (i : Fin (k+2)) :
    (∑ a : Fin 3, if a ≠ miss i then 1 else 0) = 2 := by
  classical
  generalize miss i = a
  fin_cases a <;> simp [Fin.sum_univ_succ]

private theorem mid_leaf_sum {k : ℕ} (i : Fin (k+2)) :
    (∑ b : Fin k × Fin (k-2), if i.val = b.1.val then 1 else 0) =
      if i.val < k then k-2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  by_cases h : i.val < k
  · let j : Fin k := ⟨i.val, h⟩
    have he : ∀ a : Fin k, i.val = a.val ↔ a = j := by
      intro a
      constructor
      · intro ha
        exact Fin.ext ha.symm
      · intro ha
        rw [ha]
    simp [he, h]
  · have he : ∀ a : Fin k, ¬i.val = a.val := by
      intro a ha
      have := a.isLt
      omega
    simp [he, h]

private theorem mid_degree (k : ℕ) (i : Fin (k+2)) :
    (ug k).degree (.inr (.inl i)) = 2 + (if i.val < k then k-2 else 0) +
      (if i.val = k then k-3 else 0) := by
  classical
  rw [deg_sum]
  simp only [uAdj, ind_false, Finset.sum_const_zero, zero_add]
  have hh : (∑ a : Fin 3, ind (a ≠ miss i)) = 2 := by
    calc
      _ = ∑ a : Fin 3, if a ≠ miss i then 1 else 0 :=
        Finset.sum_congr rfl (fun _ _ => ind_eq_ite _)
      _ = _ := mid_hub_sum i
  have hl : (∑ b : Fin k × Fin (k-2), ind (i.val = b.1.val)) =
      if i.val < k then k-2 else 0 := by
    calc
      _ = ∑ b : Fin k × Fin (k-2), if i.val = b.1.val then 1 else 0 :=
        Finset.sum_congr rfl (fun _ _ => ind_eq_ite _)
      _ = _ := mid_leaf_sum i
  rw [hh,hl]
  by_cases h : i.val = k <;> simp [h,ind]

private theorem leaf_degree {k : ℕ} (l : Fin k × Fin (k-2)) :
    (ug k).degree (.inr (.inr (.inl l))) = 1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨.inr (.inl ⟨l.1.val, by have := l.1.isLt; omega⟩), rfl, ?_⟩
  intro v hv
  rcases v with v | (v | (v | v)) <;> simp only [uAdj] at hv
  exact congrArg (fun x : Fin (k+2) => (Sum.inr (.inl x) : UV k)) (Fin.ext hv)

private theorem extra_degree {k : ℕ} (l : Fin (k-3)) :
    (ug k).degree (.inr (.inr (.inr l))) = 1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨.inr (.inl ⟨k, by omega⟩), rfl, ?_⟩
  intro v hv
  rcases v with v | (v | (v | v)) <;> simp only [uAdj] at hv
  exact congrArg (fun x : Fin (k+2) => (Sum.inr (.inl x) : UV k)) (Fin.ext hv)

private theorem ug_degree_le (k : ℕ) (hk : 8 ≤ k) (v : UV k) : (ug k).degree v ≤ k := by
  rcases v with v | (v | (v | v))
  · rw [hub_degree k hk]; split <;> omega
  · rw [mid_degree]; split <;> split <;> omega
  · rw [leaf_degree]; omega
  · rw [extra_degree]; omega

private theorem ug_degree_max (k : ℕ) (hk : 8 ≤ k) : ∃ v, (ug k).degree v = k := by
  refine ⟨.inl 0, ?_⟩
  rw [hub_degree k hk]
  simp

private theorem ug_edge_count (k : ℕ) (hk : 8 ≤ k) : ecard (ug k) = k^2+k+3 := by
  classical
  have h := (ug k).sum_degrees_eq_twice_card_edges
  rw [← ecard_eq_card_edgeFinset] at h
  simp only [Fintype.sum_sum_type, hub_degree k hk, mid_degree, leaf_degree, extra_degree] at h
  have hhub : (∑ a : Fin 3, if a = 2 then 8 else k) = 2*k+8 := by
    simp [Fin.sum_univ_succ]; omega
  have hextra : (∑ i : Fin (k+2), if i.val = k then k-3 else 0) = k-3 := by
    let j : Fin (k+2) := ⟨k, by omega⟩
    have he : ∀ i : Fin (k+2), i.val = k ↔ i = j := by
      intro i
      constructor
      · intro hi; exact Fin.ext hi
      · intro hi; rw [hi]
    simp [he]
  have hmid : (∑ i : Fin (k+2), if i.val < k then k-2 else 0) = k*(k-2) := by
    have he : ∀ i : Fin (k+2), (if i.val < k then k-2 else 0) =
        (if i.val < k then 1 else 0) * (k-2) := by intro i; split <;> simp_all
    simp_rw [he, ← Finset.sum_mul, card_lt (k+2) k (by omega)]
  simp only [hhub, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Fintype.card_prod, mul_one, hmid, hextra] at h
  norm_num at h
  rw [pow_two]
  have hm : k*(k-2)+2*k=k*k := by
    rw [Nat.mul_comm 2 k, ← Nat.mul_add]
    congr 1
    omega
  omega

private abbrev cv {k : ℕ} : Fin 3 ⊕ Fin (k+2) → UV k
  | .inl a => .inl a
  | .inr a => .inr (.inl a)

private theorem core_walk {k : ℕ} (a b : Fin 3 ⊕ Fin (k+2)) :
    ∃ p : (ug k).Walk (cv a) (cv b), p.length ≤ 2 := by
  rcases a with a | a <;> rcases b with b | b
  · by_cases hab : a = b
    · subst b; exact ⟨.nil, by simp⟩
    by_cases h0 : a = 0 ∨ b = 0
    · have h : (ug k).Adj (cv (.inl a)) (cv (.inl b)) := ⟨hab,h0⟩
      exact ⟨.cons h .nil, by simp⟩
    · have h1 : (ug k).Adj (cv (.inl a)) (cv (.inl 0)) :=
        ⟨fun h => h0 (.inl h), Or.inr rfl⟩
      have h2 : (ug k).Adj (cv (.inl 0)) (cv (.inl b)) :=
        ⟨fun h => h0 (.inr h.symm), Or.inl rfl⟩
      exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
  · by_cases h : a ≠ miss b
    · have h' : (ug k).Adj (cv (.inl a)) (cv (.inr b)) := h
      exact ⟨.cons h' .nil, by simp⟩
    have he : a = miss b := not_not.mp h
    let c : Fin 3 := if a = 0 then 1 else 0
    have hac : a ≠ c := by
      by_cases ha : a = 0
      · simp [c,ha]
      · simp [c,ha]
    have hz : a = 0 ∨ c = 0 := by dsimp [c]; split <;> simp_all
    have h1 : (ug k).Adj (cv (.inl a)) (cv (.inl c)) := ⟨hac,hz⟩
    have h2 : (ug k).Adj (cv (.inl c)) (cv (.inr b)) := by
      change c ≠ miss b
      rw [← he]
      exact Ne.symm hac
    exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
  · by_cases h : b ≠ miss a
    · have h' : (ug k).Adj (cv (.inr a)) (cv (.inl b)) := h
      exact ⟨.cons h' .nil, by simp⟩
    have he : b = miss a := not_not.mp h
    let c : Fin 3 := if b = 0 then 1 else 0
    have hbc : b ≠ c := by
      by_cases hb : b = 0
      · simp [c,hb]
      · simp [c,hb]
    have hz : c = 0 ∨ b = 0 := by dsimp [c]; split <;> simp_all
    have h1 : (ug k).Adj (cv (.inr a)) (cv (.inl c)) := by
      change c ≠ miss a
      rw [← he]
      exact Ne.symm hbc
    have h2 : (ug k).Adj (cv (.inl c)) (cv (.inl b)) := ⟨Ne.symm hbc,hz⟩
    exact ⟨.cons h1 (.cons h2 .nil), by simp⟩
  · have hc : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨c,ha,hb⟩ := hc (miss a) (miss b)
    have h1 : (ug k).Adj (cv (.inr a)) (cv (.inl c)) := ha
    have h2 : (ug k).Adj (cv (.inl c)) (cv (.inr b)) := hb
    exact ⟨.cons h1 (.cons h2 .nil), by simp⟩

private abbrev coreOf {k : ℕ} : UV k → Fin 3 ⊕ Fin (k+2)
  | .inl a => .inl a
  | .inr (.inl a) => .inr a
  | .inr (.inr (.inl a)) => .inr ⟨a.1.val, by have := a.1.isLt; omega⟩
  | .inr (.inr (.inr _)) => .inr ⟨k, by omega⟩

private theorem stub_walk {k : ℕ} (v : UV k) :
    ∃ p : (ug k).Walk v (cv (coreOf v)), p.length ≤ 1 := by
  rcases v with v | (v | (v | v))
  · exact ⟨.nil, by simp⟩
  · exact ⟨.nil, by simp⟩
  · have h : (ug k).Adj (.inr (.inr (.inl v))) (cv (coreOf (.inr (.inr (.inl v))))) := by rfl
    exact ⟨.cons h .nil, Nat.le_refl 1⟩
  · have h : (ug k).Adj (.inr (.inr (.inr v))) (cv (coreOf (.inr (.inr (.inr v))))) := by rfl
    exact ⟨.cons h .nil, Nat.le_refl 1⟩

private theorem ug_diameter (k : ℕ) (u v : UV k) :
    ∃ p : (ug k).Walk u v, p.length ≤ 4 := by
  obtain ⟨pu,hu⟩ := stub_walk u
  obtain ⟨pv,hv⟩ := stub_walk v
  obtain ⟨pc,hc⟩ := core_walk (coreOf u) (coreOf v)
  refine ⟨(pu.append pc).append pv.reverse, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  omega

/-- The explicit upper construction in the original article, on the numbered vertex set. -/
theorem upper_graph_exists (k : ℕ) (hk : 8 ≤ k) :
    k^2+k+3 ∈ edgeCounts k := by
  classical
  let e : UV k ≃ Fin (k^2+2) := (Fintype.equivFin _).trans (finCongr (uv_card k hk))
  let G : SimpleGraph (Fin (k^2+2)) := (ug k).map e
  let d : DecidableRel G.Adj := Classical.decRel _
  let _ : DecidableRel G.Adj := d
  let iso : ug k ≃g G := SimpleGraph.Iso.map e (ug k)
  refine ⟨G,d,?_,?_⟩
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨u,rfl⟩ := e.surjective v
      change G.degree (iso u) ≤ k
      rw [iso.degree_eq]
      exact ug_degree_le k hk u
    · obtain ⟨u,hu⟩ := ug_degree_max k hk
      exact ⟨iso u, (iso.degree_eq u).trans hu⟩
    · intro u v
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      obtain ⟨p,hp⟩ := ug_diameter k u v
      let p' : G.Walk (iso u) (iso v) := p.map iso.toHom
      have heq : p'.length = p.length := Walk.length_map iso.toHom p
      exact ⟨p', heq.le.trans hp⟩
  · rw [ecard_eq_card_edgeFinset, ← iso.card_edgeFinset_eq, ← ecard_eq_card_edgeFinset]
    exact ug_edge_count k hk

end
end ERSDiameterFour
