module

public import problems.nathanson_rminimal_bases.lean.QBridge

@[expose] public section

namespace NathansonRMinimal

def chosenC (h : ℕ) (s : Stage) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (s.M+1)).filter (fun d=>h*d∈S)

def chosenB (h : ℕ) (s : Stage) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (s.M+1)).filter (fun d=>h*d+1∈S)

theorem residue_disjoint {h x y : ℕ} (hh : 2≤h) : h*x+1≠h*y := by
  intro he
  have H := congrArg (fun z:ℕ=>z%h) he
  simp only [Nat.mul_add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt (by omega : 1<h)] at H
  omega

theorem affine_injective {h : ℕ} (hh : 0<h) (a : ℕ) :
    Function.Injective (fun x:ℕ=>h*x+a) := by
  intro x y he
  exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_right_cancel he)

theorem chosenC_valid {h r : ℕ} {s : Stage} {S : Finset ℕ}
    (hh:2≤h) (hs:Eligible h r s S) :
    ∀d∈chosenC h s S,d≤s.M ∧ d∉s.F := by
  intro d hd
  obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hd
  have hdM : d≤s.M := by simpa using hb
  obtain ⟨e,he,he'|he'⟩ := hs.2 (h*d) hm
  · exact False.elim (residue_disjoint hh he'.1.symm)
  · have H := Nat.eq_of_mul_eq_mul_left (by omega : 0<h) he'.1
    exact ⟨hdM, H.symm ▸ he'.2⟩

theorem chosenB_valid {h r : ℕ} {s : Stage} {S : Finset ℕ}
    (hh:2≤h) (hs:Eligible h r s S) :
    chosenB h s S⊆s.D := by
  intro d hd
  obtain ⟨_,hm⟩ := Finset.mem_filter.mp hd
  obtain ⟨e,he,he'|he'⟩ := hs.2 (h*d+1) hm
  · have H := affine_injective (by omega : 0<h) 1 he'.1
    exact H.symm ▸ he'.2
  · exact False.elim (residue_disjoint hh he'.1)

theorem chosen_card {h r : ℕ} {s : Stage} {S : Finset ℕ}
    (hh : 2≤h) (hs : Eligible h r s S) :
    (chosenC h s S).card+(chosenB h s S).card=r := by
  let C := (chosenC h s S).image (fun x=>h*x)
  let B := (chosenB h s S).image (fun x=>h*x+1)
  have he : S=C∪B := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd,hd'|hd'⟩ := hs.2 x hx
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
           ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd'.1 ▸ hx⟩,hd'.1.symm⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
           ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd'.1 ▸ hx⟩,hd'.1.symm⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hd).2
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hd).2
  have hd : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨c,hc,hc'⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp hy
    exact residue_disjoint hh (hb'.trans hc'.symm)
  have hC : C.card=(chosenC h s S).card := Finset.card_image_of_injective _ fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0<h) he
  have hB : B.card=(chosenB h s S).card := Finset.card_image_of_injective _ (affine_injective (by omega : 0<h) 1)
  have hc := hs.1
  rw [he,Finset.card_union_of_disjoint hd,hC,hB] at hc
  exact hc

theorem liftRep_disjoint {h : ℕ} (hh:2≤h) {t t' : Multiset ℕ} {d d' : ℕ}
    (ht : Disjoint t.toFinset t'.toFinset) (hd : d≠d') :
    Disjoint (liftRep h t d).toFinset (liftRep h t' d').toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  replace hx := Multiset.mem_toFinset.mp hx
  replace hx' := Multiset.mem_toFinset.mp hx'
  rcases Multiset.mem_add.mp hx with hx|hx <;>
    rcases Multiset.mem_add.mp hx' with hy|hy
  · obtain ⟨a,ha,ha'⟩ := Multiset.mem_map.mp hx
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp hy
    have H := affine_injective (by omega : 0<h) 1 (ha'.trans hb'.symm)
    exact Finset.disjoint_left.mp ht (Multiset.mem_toFinset.mpr ha)
      (Multiset.mem_toFinset.mpr (H.symm ▸ hb))
  · obtain ⟨a,ha,ha'⟩ := Multiset.mem_map.mp hx
    simp only [Multiset.mem_singleton] at hy
    exact residue_disjoint hh (ha'.trans hy)
  · simp only [Multiset.mem_singleton] at hx
    obtain ⟨b,hb,hb'⟩ := Multiset.mem_map.mp hy
    exact residue_disjoint hh (hb'.trans hx)
  · simp only [Multiset.mem_singleton] at hx hy
    exact hd (Nat.eq_of_mul_eq_mul_left (by omega : 0<h) (hx.symm.trans hy))

#print axioms chosen_card
#print axioms liftRep_disjoint

end NathansonRMinimal

