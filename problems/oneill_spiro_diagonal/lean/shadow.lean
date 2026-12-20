module

public import problems.oneill_spiro_diagonal.lean.incidence
public import problems.oneill_spiro_diagonal.lean.counts

/-! The active chord shadow of a D₁-saturated family. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V]

def Host (V : Type*) [Fintype V] : Finset (Finset V) := (univ : Finset V).powersetCard 3
noncomputable def Bad [Fintype V] (H : Finset (Finset V)) : Finset (Finset V) :=
  (Host V).filter fun t => weight H t ≠ 1
def Active (H : Finset (Finset V)) (p : Finset V) : Prop := ∃ h∈H, p ⊆ h
noncomputable def Shadow [Fintype V] (H : Finset (Finset V)) :=
  ((univ : Finset V).powersetCard 2).filter (Active H)
noncomputable def Inactive [Fintype V] (H : Finset (Finset V)) :=
  ((univ : Finset V).powersetCard 2).filter (fun p => ¬Active H p)

omit [LinearOrder V] in
theorem mem_host [Fintype V] {t : Finset V} : t∈Host V ↔ t.card=3 := by simp [Host]

theorem active_of_mark {H : Finset (Finset V)} {a b : V} (h : Mark H a b) :
    Active H {a,b} := by
  obtain ⟨z,_,hz⟩ := h
  refine ⟨{a,b,z},hz,?_⟩
  intro x hx; simp only [mem_insert,mem_singleton] at *; tauto

theorem mark_or_reverse_of_active {H : Finset (Finset V)} (uni : ∀ h∈H, h.card=3)
    {a b : V} (ne : a≠b) (h : Active H {a,b}) : Mark H a b ∨ Mark H b a := by
  obtain ⟨f,hf,sub⟩ := h
  have two : ({a,b}:Finset V).card=2 := by simp [ne]
  have three := uni f hf
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b}:Finset V).card < f.card by omega)
  have az : a≠z := by intro e; subst z; simp at nz
  have bz : b≠z := by intro e; subst z; simp at nz
  have sub' : ({a,b,z}:Finset V) ⊆ f := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl; exact sub (by simp); exact sub (by simp); exact hz
  have eq : ({a,b,z}:Finset V)=f := eq_of_subset_of_card_le sub' (by simp [three,ne,az,bz])
  by_cases cyc : CCW a b z
  · exact Or.inl ⟨z,cyc,by simpa only [HasTri,eq] using hf⟩
  · apply Or.inr
    refine ⟨z,?_,?_⟩
    · unfold CCW at *; grind
    · unfold HasTri; rw [show ({b,a,z}:Finset V)={a,b,z} by
        ext x; simp only [mem_insert,mem_singleton]; tauto,eq]
      exact hf

theorem active_iff_used {H : Finset (Finset V)} (sat : D1Saturated H) {a b : V} (ne : a≠b) :
    Active H {a,b} ↔ used H a b = 1 := by
  classical
  have re : ({b,a}:Finset V)={a,b} := by ext x; simp [or_comm]
  have dis := no_double_mark sat.2.1 a b
  constructor
  · intro ac; rcases mark_or_reverse_of_active sat.1 ne ac with lhs|rhs
    · have nn : ¬Mark H b a := fun m => dis ⟨lhs,m⟩
      simp [used,bit,lhs,nn]
    · have nn : ¬Mark H a b := fun m => dis ⟨m,rhs⟩
      simp [used,bit,rhs,nn]
  · intro h
    by_cases lhs : Mark H a b
    · exact active_of_mark lhs
    · have rhs : Mark H b a := by
        by_contra n; simp [used,bit,lhs,n] at h
      simpa only [re] using active_of_mark rhs

theorem uniform_missing_weight {H : Finset (Finset V)} (sat : D1Saturated H) {t : Finset V}
    (ht : t.card=3) (miss : t∉H) : 1 ≤ weight H t := by
  obtain ⟨⟨a,b,c⟩,cyc,eq⟩ := rep_exists t ht
  change t={a,b,c} at eq
  subst t
  rw [weight_triangle _ cyc]
  exact sat_missing_positive sat cyc miss

theorem lower_and_bad [Fintype V] (H : Finset (Finset V)) (sat : D1Saturated H) :
    (Host V).card ≤ (Fintype.card V - 3)*H.card + H.card ∧
    (Bad H).card + (Host V).card ≤ (Fintype.card V - 3)*H.card + 2*H.card := by
  classical
  let T := Host V
  have sub : H ⊆ T := fun t ht => mem_host.mpr (sat.1 t ht)
  let w := fun t => (weight H t).toNat
  have castw (t : Finset V) : (w t : ℤ)=weight H t :=
    Int.toNat_of_nonneg (uniform_weight_nonneg _ _)
  have bod := global_witness_budget T H (fun t ht => mem_host.mp ht) sat.1
  have ub : ∑ t∈T, w t ≤ (Fintype.card V-3)*H.card := by
    rw [mul_comm]
    exact_mod_cast (show (∑ t∈T, (w t:ℤ)) ≤ (H.card:ℤ)*((Fintype.card V-3 : ℕ):ℤ) by simpa only [castw] using bod)
  have miss (t : Finset V) (ht : t∈T) (mm : t∉H) : 1≤w t := by
    have := uniform_missing_weight sat (mem_host.mp ht) mm
    change 1≤(weight H t).toNat; omega
  constructor
  · have ss : (T \ H).card ≤ ∑ t∈T, w t := by
      calc
        _ = ∑ t∈(T \ H), 1 := by simp
        _ ≤ ∑ t∈(T \ H), w t := sum_le_sum (fun t ht => miss t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
    have card := card_sdiff_add_card_eq_card sub
    change T.card ≤ _; omega
  · have eq : Bad H = T.filter (fun t => w t≠1) := by
      ext t; change (t ∈ T.filter (fun t => weight H t ≠ 1)) ↔ _
      simp only [mem_filter]; apply and_congr_right; intro _; rw [← castw t]; simp
    rw [eq]
    exact bad_triple_budget T H sub w miss _ ub

theorem active_extension [Fintype V] {H : Finset (Finset V)} (sat : D1Saturated H)
    {a b c : V} (cyc : CCW a b c) :
    ∃ p∈Shadow H, ∃ z : V, insert z p={a,b,c} := by
  have obtainEdge {i j k : V} (c' : CCW i j k) (p : Active H {i,j}) :
      ∃ q∈Shadow H, ∃ z : V, insert z q={i,j,k} := by
    have ne : i≠j := by unfold CCW at c'; grind
    refine ⟨{i,j},?_,k,?_⟩
    · simpa [Shadow,ne] using p
    · ext x; simp only [mem_insert,mem_singleton]; tauto
  have symA {i j : V} (m : Mark H j i) : Active H {i,j} := by
    have eq : ({j,i}:Finset V)={i,j} := by ext x; simp [or_comm]
    simpa only [eq] using active_of_mark m
  by_cases mt : HasTri H a b c
  · exact obtainEdge cyc (active_of_mark (triangle_cycle cyc mt).1)
  · rcases sat_missing_has_mark sat cyc mt with m|m|m
    · exact obtainEdge cyc (symA m)
    · simpa only [show ({b,c,a}:Finset V)={a,b,c} by ext x; simp only [mem_insert,mem_singleton]; tauto]
        using obtainEdge (ccw_rotate cyc) (symA m)
    · simpa only [show ({c,a,b}:Finset V)={a,b,c} by ext x; simp only [mem_insert,mem_singleton]; tauto]
        using obtainEdge (ccw_rotate (ccw_rotate cyc)) (symA m)

theorem host_le_shadow_mul [Fintype V] (H : Finset (Finset V)) (sat : D1Saturated H) :
    (Host V).card ≤ (Shadow H).card * Fintype.card V := by
  classical
  let extension : Finset V → Finset (Finset V) := fun p => univ.image (fun z => insert z p)
  have sub : Host V ⊆ (Shadow H).biUnion extension := by
    intro t ht
    obtain ⟨⟨a,b,c⟩,cyc,eq⟩ := rep_exists t (mem_host.mp ht)
    change t={a,b,c} at eq; subst t
    obtain ⟨p,hp,z,ez⟩ := active_extension sat cyc
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨z,mem_univ _,ez⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=Shadow H) (fun p hp => (show (extension p).card ≤ Fintype.card V by
    exact card_image_le.trans (le_of_eq card_univ)))

end ConvexDiagonal
