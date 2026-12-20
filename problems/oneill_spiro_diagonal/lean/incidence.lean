module

public import problems.oneill_spiro_diagonal.lean.local

/-! Counting marked chords, repeated marks, and witnesses for missing triangles. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {V : Type*} [LinearOrder V]

private theorem triple_comm (a b c : V) :
    ({a,b,c}:Finset V) = {b,a,c} := by ext x; simp only [mem_insert,mem_singleton]; tauto

private theorem triple_rot (a b c : V) :
    ({a,b,c}:Finset V) = {b,c,a} := by ext x; simp only [mem_insert,mem_singleton]; tauto

theorem rep_exists (t : Finset V) (ht : t.card=3) :
    ∃ r : V × V × V, CCW r.1 r.2.1 r.2.2 ∧ t={r.1,r.2.1,r.2.2} := by
  obtain ⟨a,b,c,nab,nac,nbc,he⟩ := card_eq_three.mp ht
  by_cases h : CCW a b c
  · exact ⟨(a,b,c),h,he⟩
  · refine ⟨(b,a,c),?_,he.trans (triple_comm a b c)⟩
    unfold CCW at *; grind

noncomputable def rep (t : Finset V) (ht : t.card=3) : V × V × V :=
  Classical.choose (rep_exists t ht)

theorem rep_spec (t : Finset V) (ht : t.card=3) :
    CCW (rep t ht).1 (rep t ht).2.1 (rep t ht).2.2 ∧
    t={(rep t ht).1,(rep t ht).2.1,(rep t ht).2.2} :=
  Classical.choose_spec (rep_exists t ht)

noncomputable def weight (H : Finset (Finset V)) (t : Finset V) : ℤ :=
  if ht : t.card=3 then witnessCount H (rep t ht).1 (rep t ht).2.1 (rep t ht).2.2 else 0

theorem weight_triangle (H : Finset (Finset V)) {a b c : V} (h : CCW a b c) :
    weight H {a,b,c} = witnessCount H a b c := by
  have ha : a≠b := by unfold CCW at h; grind
  have hb : b≠c := by unfold CCW at h; grind
  have hc : a≠c := by unfold CCW at h; grind
  have ht : ({a,b,c}:Finset V).card=3 := by simp [ha,hb,hc]
  rw [weight, dite_eq_left ht]
  obtain ⟨cr, eq⟩ := rep_spec ({a,b,c}:Finset V) ht
  rcases oriented_triple_eq cr h eq.symm with ⟨s,t,u⟩ | ⟨s,t,u⟩ | ⟨s,t,u⟩ <;>
    rw [s,t,u] <;> unfold witnessCount <;> ring

theorem uniform_weight_nonneg (H : Finset (Finset V)) (t : Finset V) : 0 ≤ weight H t := by
  unfold weight witnessCount
  split
  · next ht =>
      exact add_nonneg (add_nonneg
        ((bit_zero_or_one _ _ _).elim (fun h => h.ge) (fun h => h ▸ (by decide)))
        ((bit_zero_or_one _ _ _).elim (fun h => h.ge) (fun h => h ▸ (by decide))))
        ((bit_zero_or_one _ _ _).elim (fun h => h.ge) (fun h => h ▸ (by decide)))
  · rfl

theorem weight_sub_sum (H : Finset (Finset V)) (t : Finset V) :
    weight H t ≤ ∑ h∈H, weight {h} t := by
  classical
  by_cases ht : t.card=3
  · obtain ⟨⟨a,b,c⟩,cyc,eq⟩ := rep_exists t ht
    change t={a,b,c} at eq
    subst t
    simp_rw [weight_triangle _ cyc, witnessCount, sum_add_distrib]
    have aux (i j : V) : bit H i j ≤ ∑ h∈H, bit {h} i j := by
      by_cases mm : Mark H i j
      · obtain ⟨z,cz,hz⟩ := mm
        have m1 : Mark {({i,j,z}:Finset V)} i j := ⟨z,cz,by simp [HasTri]⟩
        have t1 : bit {({i,j,z}:Finset V)} i j = 1 := by simp [bit,m1]
        have tH : bit H i j = 1 := by simp [bit,show Mark H i j from ⟨z,cz,hz⟩]
        rw [tH,←t1]
        apply single_le_sum (f:=fun h : Finset V => bit {h} i j) _ hz
        intro h _; rcases bit_zero_or_one ({h}:Finset (Finset V)) i j with p|p <;> omega
      · simp only [bit,ite_eq_right mm]
        apply sum_nonneg; intro h hh; split <;> decide
    exact add_le_add (add_le_add (aux _ _) (aux _ _)) (aux _ _)
  · simp [weight,ht]

private theorem singleton_pair {h : Finset V} {i j : V} (m : Mark {h} i j) : i∈h ∧ j∈h := by
  obtain ⟨z,_,e⟩ := m; simp only [HasTri,mem_singleton] at e; simp [←e]

private theorem singleton_free (h : Finset V) : ¬OppConflict {h} := by
  rintro ⟨a,b,c,d,cc,cd,tc,td⟩
  simp only [HasTri,mem_singleton] at tc td
  exact opposite_side_not_self cc cd (tc.trans td.symm)

theorem two_reverse_impossible {h : Finset V} (hh : h.card=3) {a b c : V} (cyc : CCW a b c)
    (u : Mark {h} b a) (v : Mark {h} c b) : False := by
  obtain ⟨hb,ha⟩ := singleton_pair u; obtain ⟨hc,_⟩ := singleton_pair v
  have s : ({a,b,c}:Finset V) ⊆ h := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have ht : ({a,b,c}:Finset V).card=3 := by
    have hab : a≠b := by unfold CCW at cyc; grind
    have hbc : b≠c := by unfold CCW at cyc; grind
    have hac : a≠c := by unfold CCW at cyc; grind
    simp [hab,hbc,hac]
  have e := eq_of_subset_of_card_le s (le_of_eq (hh.trans ht.symm))
  have m : Mark {h} a b := ⟨c,cyc,by simpa [HasTri] using e⟩
  exact no_double_mark (singleton_free h) _ _ ⟨m,u⟩

theorem weight_singleton_at_most_one {h : Finset V} (hh : h.card=3) {a b c : V}
    (cyc : CCW a b c) : witnessCount {h} a b c ≤ 1 := by
  classical
  have h1 := two_reverse_impossible hh cyc
  have h2 := two_reverse_impossible hh (ccw_rotate cyc)
  have h3 := two_reverse_impossible hh (ccw_rotate (ccw_rotate cyc))
  unfold witnessCount bit; split <;> split <;> split <;> first | omega | tauto


/-- For a fixed positively ordered triangle, each outside vertex produces precisely the
neighbor obtained by replacing the corner opposite the side that separates them. -/
noncomputable def replacement (a b c x : V) : Finset V := by
  classical
  exact if CCW b a x then {a,b,x} else if CCW c b x then {b,c,x} else {c,a,x}

noncomputable def possibleNeighbors [Fintype V] (a b c : V) : Finset (Finset V) := by
  classical
  exact (univ \ ({a,b,c}:Finset V)).image (replacement a b c)

theorem possibleNeighbors_card [Fintype V] {a b c : V} (h : CCW a b c) :
    (possibleNeighbors a b c).card ≤ Fintype.card V - 3 := by
  have ha : a≠b := by unfold CCW at h; grind
  have hb : b≠c := by unfold CCW at h; grind
  have hc : a≠c := by unfold CCW at h; grind
  unfold possibleNeighbors
  apply card_image_le.trans
  rw [card_sdiff_of_subset (subset_univ _)]
  simp [ha,hb,hc]

theorem reverse_neighbor [Fintype V] {a b c i j k : V} (orig : CCW a b c) (candidate : CCW i j k)
    (u : Mark {({a,b,c}:Finset V)} j i) :
    ({i,j,k}:Finset V) ∈ possibleNeighbors a b c := by
  classical
  obtain ⟨z,cz,ez⟩ := u
  simp only [HasTri,mem_singleton] at ez
  unfold possibleNeighbors
  apply mem_image.mpr
  refine ⟨k,?_,?_⟩
  · rcases oriented_triple_eq cz orig ez with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      subst_vars <;> simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton] <;>
      unfold CCW at * <;> grind
  · rcases oriented_triple_eq cz orig ez with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
      subst_vars
    all_goals
      unfold replacement
      split <;> (try split) <;> (first | exact triple_comm _ _ _ | (unfold CCW at *; grind))

theorem face_bound [Fintype V] (t : Finset V) (ht : t.card=3) {a b c : V}
    (orig : CCW a b c) :
    weight {({a,b,c}:Finset V)} t ≤ (if t∈possibleNeighbors a b c then (1:ℤ) else 0) := by
  classical
  obtain ⟨⟨i,j,k⟩,cyc,eq⟩ := rep_exists t ht
  change t={i,j,k} at eq
  subst t
  rw [weight_triangle _ cyc]
  have ha : a≠b := by unfold CCW at orig; grind
  have hb : b≠c := by unfold CCW at orig; grind
  have hc : a≠c := by unfold CCW at orig; grind
  have size : ({a,b,c}:Finset V).card=3 := by simp [ha,hb,hc]
  split
  · exact weight_singleton_at_most_one size cyc
  · next nn =>
      have h1 : ¬Mark {({a,b,c}:Finset V)} j i := fun m => nn (reverse_neighbor orig cyc m)
      have h2 : ¬Mark {({a,b,c}:Finset V)} k j := by
        intro m; apply nn
        rw [triple_rot i j k]
        exact reverse_neighbor orig (ccw_rotate cyc) m
      have h3 : ¬Mark {({a,b,c}:Finset V)} i k := by
        intro m; apply nn
        rw [triple_rot i j k, triple_rot j k i]
        exact reverse_neighbor orig (ccw_rotate (ccw_rotate cyc)) m
      simp [witnessCount,bit,h1,h2,h3]

theorem fixed_triangle_budget [Fintype V] (T : Finset (Finset V)) (ts : ∀ t∈T, t.card=3)
    {h : Finset V} (hs : h.card=3) :
    (∑ t∈T, weight {h} t) ≤ ((Fintype.card V - 3 : ℕ):ℤ) := by
  classical
  obtain ⟨⟨a,b,c⟩,cyc,eq⟩ := rep_exists h hs
  change h={a,b,c} at eq; subst h
  have ub := sum_le_sum (fun t (ht : t∈T) => face_bound t (ts t ht) cyc)
  rw [sum_boole] at ub
  apply ub.trans
  exact_mod_cast (card_le_card (show (T.filter fun t => t∈possibleNeighbors a b c) ⊆
      possibleNeighbors a b c from fun t ht => (mem_filter.mp ht).2)).trans (possibleNeighbors_card cyc)

/-- The literal conflict incidence estimate for the actual uniform geometric hypergraph. -/
theorem global_witness_budget [Fintype V] (T H : Finset (Finset V))
    (ts : ∀ t∈T, t.card=3) (hs : ∀ h∈H, h.card=3) :
    (∑ t∈T, weight H t) ≤ (H.card : ℤ) * ((Fintype.card V - 3 : ℕ):ℤ) := by
  calc
    _ ≤ ∑ t∈T, ∑ h∈H, weight {h} t := sum_le_sum (fun t _ => weight_sub_sum H t)
    _ = ∑ h∈H, ∑ t∈T, weight {h} t := sum_comm
    _ ≤ ∑ _h∈H, ((Fintype.card V - 3 : ℕ):ℤ) := sum_le_sum (fun h hh => fixed_triangle_budget T ts (hs h hh))
    _ = _ := by simp


end ConvexDiagonal
