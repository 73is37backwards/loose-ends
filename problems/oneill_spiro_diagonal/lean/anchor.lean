module

public import problems.oneill_spiro_diagonal.lean.shadow

/-! Using an anchor vertex to control triangles outside the exceptional pairs. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def interAt (S : Finset (Finset V)) (b : V) := S.filter fun t => b∈t

theorem uniform_interAt (S : Finset (Finset V)) (k : ℕ) (uniform : ∀ t∈S, t.card=k) :
    ∑ b : V, (interAt S b).card = k * S.card := by
  classical
  have one (b : V) : (interAt S b).card = ∑ t∈S, (if b∈t then 1 else 0) := by
    simp [interAt]
  simp_rw [one]
  rw [sum_comm]
  have count (t : Finset V) : (∑ b : V, if b∈t then 1 else 0) = t.card := by simp
  simp_rw [count]
  simpa [mul_comm] using sum_const_nat uniform

theorem choose_anchor [Nonempty V] (H : Finset (Finset V)) :
    ∃ b : V, Fintype.card V *
      ((interAt (Bad H) b).card + Fintype.card V * (interAt (Inactive H) b).card)
      ≤ 3*(Bad H).card + 2*Fintype.card V*(Inactive H).card := by
  classical
  let n := Fintype.card V
  have s₁ := uniform_interAt (Bad H) 3 (fun t ht => mem_host.mp (mem_filter.mp ht).1)
  have s₂ := uniform_interAt (Inactive H) 2 (fun p hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2)
  by_contra! h
  have bound := Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun b hb => h b)
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,s₁,s₂] at bound
  nlinarith only [bound]

def pairedStar (b : V) := (univ : Finset V).image (fun i => ({b,i} : Finset V))

noncomputable def pool (H : Finset (Finset V)) (b : V) : Finset (Finset V) :=
   ((pairedStar b ∪ Inactive H) ∪ (interAt (Bad H) b).image (fun t => t.erase b)) ∪
   (interAt (Inactive H) b).biUnion (fun p => (univ : Finset V).image (fun j => insert j (p.erase b)))

noncomputable def exceptPairs (H : Finset (Finset V)) (b : V) : Finset (Finset V) :=
   (univ.powersetCard 2) ∩ pool H b

theorem except_card (H : Finset (Finset V)) (b : V) :
    (exceptPairs H b).card ≤ Fintype.card V + (Inactive H).card +
      (interAt (Bad H) b).card + Fintype.card V * (interAt (Inactive H) b).card := by
  classical
  have ub0 : (pairedStar b).card ≤ Fintype.card V := card_image_le.trans (le_of_eq card_univ)
  have ub1 : ((interAt (Bad H) b).image (fun t => t.erase b)).card ≤ _ := card_image_le
  have ub2 : ((interAt (Inactive H) b).biUnion (fun p => (univ : Finset V).image (fun j => insert j (p.erase b)))).card ≤
      (interAt (Inactive H) b).card * Fintype.card V := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s:=interAt (Inactive H) b) (fun p hp =>
      (show ((univ : Finset V).image (fun j => insert j (p.erase b))).card ≤ Fintype.card V from
        card_image_le.trans (le_of_eq card_univ)))
  unfold exceptPairs
  apply (card_le_card inter_subset_right).trans
  unfold pool
  refine (card_union_le _ _).trans ?_
  apply add_le_add ?_ (by simpa [mul_comm] using ub2)
  apply (card_union_le _ _).trans
  apply add_le_add ?_ ub1
  exact (card_union_le _ _).trans (add_le_add ub0 le_rfl)

theorem good_arc_forward (H : Finset (Finset V)) (sat : D1Saturated H)
    (b i j : V) (marked : Mark H i j) (good : ({i,j}:Finset V)∉exceptPairs H b) :
    AnchorLt H b i j := by
  classical
  have ne : i≠j := by obtain ⟨z,cyc,_⟩ := marked; unfold CCW at cyc; grind
  have chord : ({i,j}:Finset V)∈(univ : Finset V).powersetCard 2 := by simp [ne]
  have notpool : ({i,j}:Finset V)∉pool H b := fun h => good (mem_inter.mpr ⟨chord,h⟩)
  simp only [pool,mem_union,not_or] at notpool
  obtain ⟨⟨⟨nostar,noinactive⟩,notbad⟩,nospoke⟩ := notpool
  have bi : b≠i := by rintro rfl; apply nostar; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have bj : b≠j := by
    rintro rfl; apply nostar; exact mem_image.mpr ⟨i,mem_univ _,by ext x; simp [or_comm]⟩
  have activeSpoke (x y : V) (bx : b≠x) (eq : ({y,x}:Finset V)={i,j}) : Active H {b,x} := by
    by_contra no
    apply nospoke
    apply mem_biUnion.mpr
    refine ⟨{b,x},?_,mem_image.mpr ⟨y,mem_univ _,?_⟩⟩
    · simp [interAt,Inactive,bx,no]
    · simpa [bx] using eq
  have ai := activeSpoke i j bi (by ext x; simp [or_comm])
  have aj := activeSpoke j i bj rfl
  have ui := (active_iff_used sat bi).mp ai
  have uj := (active_iff_used sat bj).mp aj
  have uij := (active_iff_used sat ne).mp (active_of_mark marked)
  have wij : weight H {b,i,j} = 1 := by
    by_contra no
    apply notbad
    apply mem_image.mpr
    refine ⟨{b,i,j},?_,?_⟩
    · simp [interAt,Bad,mem_host,bi,bj,ne,no]
    · simp [bi,bj]
  by_cases cyc : CCW b i j
  · have w := (weight_triangle H cyc).symm.trans wij
    exact (anchored_orientation cyc ui uj uij w).1 marked
  · have cyc' : CCW b j i := by unfold CCW at *; grind
    have eq : ({b,j,i}:Finset V)={b,i,j} := by ext x; simp only [mem_insert,mem_singleton]; tauto
    have w := (weight_triangle H cyc').symm.trans (eq ▸ wij)
    have uji : used H j i=1 := by simpa [used,add_comm] using uij
    exact (anchored_orientation cyc' uj ui uji w).2 marked

/-- Every hyperedge meets the exceptional-chord portfolio, in the sharp geometric sense
that it must actually contain one of the exceptional chords. -/
theorem hit_exception (H : Finset (Finset V)) (sat : D1Saturated H) (b : V)
    {t : Finset V} (ht : t∈H) : ∃ p∈exceptPairs H b, p⊆t := by
  classical
  obtain ⟨⟨i,j,k⟩,cyc,eq⟩ := rep_exists t (sat.1 t ht)
  change t={i,j,k} at eq
  subst t
  obtain ⟨h1,h2,h3⟩ := triangle_cycle cyc ht
  by_contra! no
  have h₁ := good_arc_forward H sat b i j h1 (fun h => no {i,j} h (by
    intro x hx; simp only [mem_insert,mem_singleton] at *; tauto))
  have h₂ := good_arc_forward H sat b j k h2 (fun h => no {j,k} h (by
    intro x hx; simp only [mem_insert,mem_singleton] at *; tauto))
  have h₃ := good_arc_forward H sat b k i h3 (fun h => no {k,i} h (by
    intro x hx; simp only [mem_insert,mem_singleton] at *; tauto))
  exact no_three_forward h₁ h₂ h₃


noncomputable def faceDegree (H : Finset (Finset V)) (p : Finset V) : ℕ :=
  (H.filter fun t => p⊆t).card

omit [Fintype V] in
theorem degree_positive_iff (H : Finset (Finset V)) (p : Finset V) :
    0 < faceDegree H p ↔ Active H p := by
  classical
  simp [faceDegree,Active,card_pos,Finset.Nonempty]

theorem degree_sum (H : Finset (Finset V)) (uni : ∀ t∈H,t.card=3) :
    ∑ p∈((univ : Finset V).powersetCard 2), faceDegree H p = 3*H.card := by
  classical
  have cnt (p : Finset V) : faceDegree H p = ∑ t∈H, (if p⊆t then 1 else 0) := by
    simp [faceDegree]
  simp_rw [cnt]; rw [sum_comm]
  apply Eq.trans _ (show H.card*3=3*H.card by ring)
  apply sum_const_nat
  intro t ht
  have eq : (((univ : Finset V).powersetCard 2).filter (fun p => p⊆t))=t.powersetCard 2 := by
    ext p; simp [mem_powersetCard,and_comm]
  simp [eq,card_powersetCard,uni t ht]

noncomputable def repeatCharge (H : Finset (Finset V)) :=
  ∑ p∈((univ : Finset V).powersetCard 2), (faceDegree H p - 1)

theorem repeat_identity (H : Finset (Finset V)) (uni : ∀ t∈H,t.card=3) :
    repeatCharge H + ((univ : Finset V).powersetCard 2).card = 3*H.card+(Inactive H).card := by
  classical
  let C := (univ : Finset V).powersetCard 2
  have count := pair_usage C (faceDegree H)
  have shadow : C.filter (fun p => 0 < faceDegree H p) = Shadow H := by
    ext p; simp only [C,Shadow,mem_filter,degree_positive_iff]
  rw [shadow,degree_sum H uni] at count
  have split : (Shadow H).card + (Inactive H).card = C.card :=
    card_filter_add_card_filter_not (s:=C) (Active H)
  change _ + C.card = _
  change repeatCharge H + (Shadow H).card = _ at count
  omega

theorem covered_by_hits (H : Finset (Finset V)) (sat : D1Saturated H) (b : V) :
    H.card ≤ (exceptPairs H b).card + repeatCharge H := by
  classical
  let K := exceptPairs H b
  let term (p t : Finset V) : ℕ := if p⊆t then 1 else 0
  have bound t (ht : t∈H) : 1 ≤ ∑ p∈K, term p t := by
    obtain ⟨p,hp,sub⟩ := hit_exception H sat b ht
    have e : term p t=1 := by simp [term,sub]
    rw [←e]
    exact single_le_sum (f:=fun q => term q t) (fun q _ => Nat.zero_le _) hp
  have conv (p : Finset V) : (∑ t∈H, term p t)=faceDegree H p := by
    simp [faceDegree,term]
  have count : H.card ≤ ∑ p∈K, faceDegree H p := by
    calc
      _ = ∑ _t∈H, 1 := by simp
      _ ≤ ∑ t∈H, ∑ p∈K, term p t := sum_le_sum bound
      _ = ∑ p∈K, ∑ t∈H, term p t := sum_comm
      _ = _ := sum_congr rfl fun p _ => conv p
  apply count.trans
  exact exceptional_charges _ K inter_subset_left _


end ConvexDiagonal
