module
public import problems.erdos_0983.lean.growth.ForestLift
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators
variable {α β : Type*} [DecidableEq β]

def separated (C:Finset α) (g h:α→β) (L:ℕ) (R:Finset β) : Prop :=
  ∀ u∈R,∀ v∈R,u≠v→v∉ball C g h u L

/-- A largest separated root set covers every vertex within radius L. -/
theorem separated_cover (C:Finset α) (V:Finset β) (g h:α→β) (L:ℕ)
    (hsym:∀ x z:β,z∈ball C g h x L→x∈ball C g h z L) :
    ∃ R⊆V,separated C g h L R ∧ ∀ v∈V,∃ r∈R,v∈ball C g h r L := by
  classical
  let choices := V.powerset.filter (separated C g h L)
  have hne : choices.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [separated]⟩⟩
  obtain ⟨R,hR,hmax⟩ := exists_max_image choices Finset.card hne
  have hRv := mem_powerset.mp (mem_filter.mp hR).1
  have hsep := (mem_filter.mp hR).2
  refine ⟨R,hRv,hsep,?_⟩
  intro v hv
  by_contra! hno
  have hvR : v∉R := fun H=>hno v H (ball_root C g h v L)
  let R' := insert v R
  have hR' : R'∈choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv,hRv⟩),?_⟩
    intro x hx z hz hne hreach
    rcases mem_insert.mp hx with Hx|Hx <;> rcases mem_insert.mp hz with Hz|Hz
    · exact hne (Hx.trans Hz.symm)
    · subst x
      exact hno z Hz (hsym v z hreach)
    · subst z
      exact hno x Hx hreach
    · exact hsep x Hx z Hz hne hreach
  have hcard := hmax R' hR'
  rw [card_insert_of_notMem hvR] at hcard
  omega

noncomputable def multiDepth (C:Finset α) (g h:α→β) (R:Finset β) (v:β) : ℕ := by
  classical
  exact if h : ∃ i:ℕ,∃ r∈R,v∈ball C g h r i then Nat.find h else 0

theorem multiDepth_le {C:Finset α} {g h:α→β} {R:Finset β} {v r:β} {i:ℕ}
    (hr:r∈R) (hv:v∈ball C g h r i) : multiDepth C g h R v ≤ i := by
  classical
  unfold multiDepth
  have H : ∃ j:ℕ,∃ r∈R,v∈ball C g h r j := ⟨i,r,hr,hv⟩
  rw [dite_eq_left H]
  exact Nat.find_min' H ⟨r,hr,hv⟩

theorem multiDepth_mem {C:Finset α} {g h:α→β} {R:Finset β} {v r:β} {i:ℕ}
    (hr:r∈R) (hv:v∈ball C g h r i) :
    ∃ q∈R,v∈ball C g h q (multiDepth C g h R v) := by
  classical
  unfold multiDepth
  have H : ∃ j:ℕ,∃ r∈R,v∈ball C g h r j := ⟨i,r,hr,hv⟩
  rw [dite_eq_left H]
  exact Nat.find_spec H

theorem multiDepth_root {C:Finset α} {g h:α→β} {R:Finset β} {v:β} (hv:v∈R) :
    multiDepth C g h R v=0 :=
  Nat.eq_zero_of_le_zero (multiDepth_le (C:=C) (g:=g) (h:=h) (i:=0) hv (mem_singleton_self v))

theorem multi_parent {C:Finset α} {g h:α→β} {V R:Finset β} {L:ℕ}
    (hV:∀ e∈C,g e∈V ∧ h e∈V)
    (hcover:∀ v∈V,∃ r∈R,v∈ball C g h r L)
    {v:β} (hv:v∈V) (hn:v∉R) :
    ∃ e∈C,∃ z∈V,multiDepth C g h R z<multiDepth C g h R v ∧
      ((g e=v ∧ h e=z) ∨ (h e=v ∧ g e=z)) := by
  classical
  obtain ⟨r,hr,hvr⟩ := hcover v hv
  obtain ⟨q,hq,hvq⟩ := multiDepth_mem hr hvr
  cases hd : multiDepth C g h R v with
  | zero =>
    rw [hd] at hvq
    have H := mem_singleton.mp hvq
    exact (hn (H.symm ▸ hq)).elim
  | succ i =>
    have hnot : v∉ball C g h q i := by
      intro H
      have Hle := multiDepth_le hq H
      rw [hd] at Hle
      omega
    rw [hd] at hvq
    change v ∈ ball C g h q i ∪ edgeVertices (edgeIncident C g h (ball C g h q i)) g h at hvq
    rcases mem_union.mp ((mem_union.mp hvq).resolve_left hnot) with H|H
    · obtain ⟨e,he,hew⟩ := mem_image.mp H
      have hin := (mem_filter.mp he)
      have hz : h e∈ball C g h q i := hin.2.resolve_left (by simpa [hew] using hnot)
      exact ⟨e,hin.1,h e,(hV e hin.1).2,Nat.lt_succ_of_le (multiDepth_le hq hz),Or.inl ⟨hew,rfl⟩⟩
    · obtain ⟨e,he,hew⟩ := mem_image.mp H
      have hin := (mem_filter.mp he)
      have hz : g e∈ball C g h q i := hin.2.resolve_right (by simpa [hew] using hnot)
      exact ⟨e,hin.1,g e,(hV e hin.1).1,Nat.lt_succ_of_le (multiDepth_le hq hz),Or.inr ⟨hew,rfl⟩⟩

def descend (p:β→β) (v:β) : ℕ→β
  | 0=>v
  | i+1=>descend p (p v) i

omit [DecidableEq β] in
theorem descend_fixed {p:β→β} {v:β} (hp:p v=v) (i:ℕ) :
    descend p v i=v := by
  induction i with
  | zero => rfl
  | succ i ih => simp [descend,hp,ih]

omit [DecidableEq β] in
theorem descend_comm (p:β→β) (v:β) (i:ℕ) :
    descend p (p v) i=p (descend p v i) := by
  induction i generalizing v with
  | zero=>rfl
  | succ i ih=>exact ih (p v)

theorem descend_root {V R:Finset β} {p:β→β} {d:β→ℕ}
    (_hR : R ⊆ V) (hp:∀v∈V,p v∈V) (hfix:∀v∈R,p v=v)
    (hdec:∀v∈V,v∉R→d (p v)<d v) :
    ∀ i v, v ∈ V → d v ≤ i → descend p v i ∈ R := by
  intro i
  induction i with
  | zero =>
    intro v hv hd
    by_contra H
    simp only [descend] at H
    have := hdec v hv H
    omega
  | succ i ih =>
    intro v hv hd
    by_cases H:v∈R
    · simpa [descend_fixed (hfix v H)] using H
    · exact ih (p v) (hp v hv) (by have := hdec v hv H; omega)

theorem rootForest_exists [Inhabited α] (C:Finset α) (V:Finset β) (g h:α→β) (L:ℕ)
    (hV:∀ e∈C,g e∈V ∧ h e∈V)
    (hsym:∀ x z:β,z∈ball C g h x L→x∈ball C g h z L) :
    ∃ F:RootForest C V g h L,separated C g h L F.roots := by
  classical
  obtain ⟨R,hRV,hsep,hcover⟩ := separated_cover C V g h L hsym
  let d := multiDepth C g h R
  have hex (v:β) (hv:v∈V\R) :
      ∃ e∈C,∃ z∈V,d z<d v ∧ ((g e=v ∧ h e=z) ∨ (h e=v ∧ g e=z)) :=
    multi_parent hV hcover (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
  let ed := fun v:β=>if hv:v∈V\R then Classical.choose (hex v hv) else default
  let p := fun v:β=>if hv:v∈V\R then Classical.choose (Classical.choose_spec (hex v hv)).2 else v
  have H (v:β) (hv:v∈V\R) :
      ed v∈C ∧ p v∈V ∧ d (p v)<d v ∧
      ((g (ed v)=v ∧ h (ed v)=p v) ∨ (h (ed v)=v ∧ g (ed v)=p v)) := by
    dsimp [ed,p]
    rw [dite_eq_left hv,dite_eq_left hv]
    exact ⟨(Classical.choose_spec (hex v hv)).1,(Classical.choose_spec (Classical.choose_spec (hex v hv)).2).1,
      (Classical.choose_spec (Classical.choose_spec (hex v hv)).2).2⟩
  have hp : ∀v∈V,p v∈V := by
    intro v hv
    by_cases H':v∈V\R
    · exact (H v H').2.1
    · dsimp [p]
      rw [dite_eq_right H']
      exact hv
  have hpfix : ∀v∈R,p v=v := by
    intro v hv
    have H' : v∉V\R := fun h=>(mem_sdiff.mp h).2 hv
    dsimp [p]
    rw [dite_eq_right H']
  have hdec : ∀v∈V,v∉R→d (p v)<d v := fun v hv hn=>(H v (mem_sdiff.mpr ⟨hv,hn⟩)).2.2.1
  have hdep : ∀v∈V,d v≤L := by
    intro v hv
    obtain ⟨r,hr,hv'⟩ := hcover v hv
    exact multiDepth_le hr hv'
  let r := fun v=>descend p v L
  have hrV : ∀v∈V,r v∈R := fun v hv=>descend_root hRV hp hpfix hdec L v hv (hdep v hv)
  refine ⟨⟨R,r,p,d,ed,hRV,hrV,hp,?_,?_,hdep,?_⟩,hsep⟩
  · intro v hv
    exact ⟨descend_fixed (hpfix v hv) L,hpfix v hv,multiDepth_root hv⟩
  · intro v hv
    exact (descend_comm p v L).trans (hpfix (r v) (hrV v hv))
  · intro v hv hn
    obtain ⟨h1,_,h2,h3⟩ := H v (mem_sdiff.mpr ⟨hv,hn⟩)
    exact ⟨h1,h2,h3⟩

#print axioms separated_cover
#print axioms rootForest_exists
end Erdos983Intermediate.Growth
