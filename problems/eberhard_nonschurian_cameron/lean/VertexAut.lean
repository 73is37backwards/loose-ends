module

public import problems.eberhard_nonschurian_cameron.lean.Primitive

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.VertexAut
open Johnson Blocks Primitive VertexCounts

variable {m k : ℕ}

def Strong (φ : Equiv.Perm (PV m k)) : Prop :=
  ∀ x y, color (φ x) (φ y) = color x y

def Even {k : ℕ} (i : Idx k) : Prop := i.1 = 0 ∨ i.1 = 2

def EvenAgree (x y : PV m k) : Prop := ∀ j, Even j → x j = y j

theorem dist_zero_iff (u v : Vertex m k) : dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hh : (u.1 \ v.1).card = 0 := congrArg Fin.val h
    have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hh)
    exact Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [u.2,v.2]))
  · rintro rfl; apply Fin.ext; simp [Johnson.dist]

theorem sum_label_invariant {A : Type*} [AddCommMonoid A] (φ : Equiv.Perm (PV m k))
    (hf : Strong φ) (f : Fin (k+1) → A) (x y : PV m k) :
    (∑ i, f (dist (φ x i) (φ y i))) = ∑ i, f (dist (x i) (y i)) := by
  obtain ⟨p,hp⟩ := split_histogram_refines (R := ℝ) _ _ (hf x y)
  change (∑ i, f (relWord dist (φ x) (φ y) i)) = ∑ i, f (relWord dist x y i)
  rw [hp]
  symm
  apply Fintype.sum_equiv p
  intro i; rfl

theorem johnson_nontrivial (hm : 2*k ≤ m) (hk : 1 ≤ k) :
    ∃ a b : Vertex m k, a ≠ b := by
  obtain ⟨a,b,h⟩ := dist_exists hm (⟨1,by omega⟩ : Fin (k+1))
  refine ⟨a,b,?_⟩
  intro e; have h0 := (dist_zero_iff a b).mpr e
  have hc : (0:ℕ) = 1 := congrArg Fin.val (h0.symm.trans h)
  omega

/-- Each component is automatically a Johnson isometry once the product
permutation is known to have Hamming wreath-product form. -/
theorem components_preserve_dist
    (φ : Equiv.Perm (PV m k)) (hf : Strong φ) (π : Equiv.Perm (Idx k))
    (g : Idx k → Equiv.Perm (Vertex m k)) (h : ∀ x i, φ x (π i) = g i (x i))
    (i : Idx k) (s t : Vertex m k) : dist (g i s) (g i t) = dist s t := by
  classical
  let x : PV m k := fun _ => s
  let y : PV m k := Function.update x i t
  have eq := sum_label_invariant φ hf Fin.val x y
  have idx : (∑ j, (dist (φ x j) (φ y j)).val) =
      ∑ j, (dist (φ x (π j)) (φ y (π j))).val := by
    symm; apply Fintype.sum_equiv π; intro j; rfl
  rw [idx] at eq
  simp_rw [h] at eq
  have hleft : (∑ j, (dist (g j (x j)) (g j (y j))).val) = (dist (g i s) (g i t)).val := by
    rw [Finset.sum_eq_single i]
    · simp [x,y]
    · intro j _ hj
      rw [show y j=x j from Function.update_of_ne hj _ _,(dist_zero_iff _ _).mpr rfl]
      rfl
    · simp
  have hright : (∑ j, (dist (x j) (y j)).val) = (dist s t).val := by
    rw [Finset.sum_eq_single i]
    · simp [x,y]
    · intro j _ hj
      rw [show y j=x j from Function.update_of_ne hj _ _,(dist_zero_iff _ _).mpr rfl]
      rfl
    · simp
  exact Fin.ext ((hleft.symm.trans eq).trans hright)

theorem induced_splitStrong (hm : 2*k ≤ m) (φ : Equiv.Perm (PV m k)) (hf : Strong φ)
    (π : Equiv.Perm (Idx k)) (g : Idx k → Equiv.Perm (Vertex m k))
    (h : ∀ x i, φ x (π i) = g i (x i)) : SplitStrong ℝ π.symm := by
  intro w
  let x : PV m k := fun j => (representative hm (w j)).1
  let y : PV m k := fun j => (representative hm (w j)).2
  have hw : relWord dist x y = w := funext (fun j => dist_representative hm (w j))
  have he : relWord dist (φ x) (φ y) = w ∘ π.symm := by
    funext j
    obtain ⟨j,rfl⟩ := π.surjective j
    change dist (φ x (π j)) (φ y (π j)) = _
    rw [h,h,components_preserve_dist φ hf π g h]
    simpa using dist_representative hm (w j)
  change splitLabel ℝ _ = splitLabel ℝ _
  rw [← he,← hw]
  exact hf x y

theorem even_agree_equivalence : Equivalence (EvenAgree (m:=m) (k:=k)) :=
  ⟨fun _ _ _ => rfl,fun h i hi => (h i hi).symm,fun h h' i hi => (h i hi).trans (h' i hi)⟩

theorem even_agree_nontrivial (hm : 2*k ≤ m) (hk : 1 ≤ k) :
    (∃ x y : PV m k, EvenAgree x y ∧ x ≠ y) ∧ (∃ x y : PV m k, ¬EvenAgree x y) := by
  classical
  obtain ⟨a,b,hab⟩ := johnson_nontrivial hm hk
  let x : PV m k := fun _ => a
  let t : Idx k := (1,0)
  let u : Idx k := (0,0)
  refine ⟨⟨x,Function.update x t b,?_,?_⟩,⟨x,Function.update x u b,?_⟩⟩
  · intro i hi
    have hne : i ≠ t := by rintro rfl; simp [t,Even] at hi
    simp [Function.update_of_ne hne]
  · intro he; have ht := congrFun he t
    exact hab (by simpa [x] using ht)
  · intro he; have ht := he u (by simp [u,Even])
    exact hab (by simpa [x] using ht)

/-- Every symmetry with a coordinate decomposition preserves the same
nontrivial equivalence relation on the actual product vertices. -/
theorem even_agree_of_decomposition (hm : 2*k ≤ m) (hk : 2 ≤ k)
    (φ : Equiv.Perm (PV m k)) (hf : Strong φ) (π : Equiv.Perm (Idx k))
    (g : Idx k → Equiv.Perm (Vertex m k)) (h : ∀ x i, φ x (π i) = g i (x i))
    (x y : PV m k) (hxy : EvenAgree x y) : EvenAgree (φ x) (φ y) := by
  have hs := induced_splitStrong hm φ hf π g h
  let a : Fin (k+1) := ⟨0,by omega⟩
  let b : Fin (k+1) := ⟨1,by omega⟩
  let c : Fin (k+1) := ⟨2,by omega⟩
  have ab : a≠b := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  have ac : a≠c := by intro e; have q : (0:ℕ)=2 := congrArg Fin.val e; omega
  have bc : b≠c := by intro e; have q : (1:ℕ)=2 := congrArg Fin.val e; omega
  intro i hi
  have he : Even (π.symm i) := (splitStrong_preservesEvenBlock π.symm hs a b c ab ac bc i.1 i.2).mpr hi
  have hh := hxy (π.symm i) he
  simpa only [Equiv.apply_symm_apply] using (h x (π.symm i)).trans ((congrArg (g (π.symm i)) hh).trans (h y _).symm)

/-- Coordinatewise relabelings of the ground m-set are enough for transitivity;
in particular 'imprimitive' is not just nontransitivity on the vertices. -/
theorem strong_transitive (x y : PV m k) : ∃ φ : Equiv.Perm (PV m k), Strong φ ∧ φ x=y := by
  classical
  have hex (j : Idx k) : ∃ e : Equiv.Perm (Vertex m k),
      e (x j)=y j ∧ ∀ u v, dist (e u) (e v)=dist u v := by
    have hh : dist (x j) (x j) = dist (y j) (y j) :=
      ((dist_zero_iff _ _).mpr rfl).trans ((dist_zero_iff _ _).mpr rfl).symm
    obtain ⟨σ,h,_,hD⟩ := pair_homogeneous _ _ _ _ hh
    exact ⟨σ,h,hD⟩
  choose e he hd using hex
  let φ : Equiv.Perm (PV m k) := Equiv.piCongrRight e
  refine ⟨φ,?_,?_⟩
  · intro s t
    apply congrArg (splitLabel ℝ)
    funext j
    exact hd j _ _
  · funext j; exact he j

/-- A nontrivial strong-invariant equivalence rules out any Schurian
realization because the scheme itself is primitive. -/
theorem nonschurian_of_even_invariant (hm : 2*k+1 ≤ m) (hk : 2 ≤ k)
    (inv : ∀ (φ : Equiv.Perm (PV m k)), Strong φ → ∀ x y, EvenAgree x y → EvenAgree (φ x) (φ y))
    (G : Set (Equiv.Perm (PV m k))) :
    ¬ (∀ a b c d : PV m k, color a b = color c d ↔ ∃ φ ∈ G, φ a=c ∧ φ b=d) := by
  intro hg
  have hs (φ : Equiv.Perm (PV m k)) (hφ : φ ∈ G) : Strong φ := by
    intro x y; symm; exact (hg _ _ _ _).mpr ⟨φ,hφ,rfl,rfl⟩
  have col (a b c d : PV m k) (hc : color a b = color c d)
      (h : EvenAgree a b) : EvenAgree c d := by
    obtain ⟨φ,hφ,rfl,rfl⟩ := (hg _ _ _ _).mp hc
    exact inv _ (hs _ hφ) _ _ h
  obtain ⟨⟨a,b,hab,ne⟩,⟨c,d,ncd⟩⟩ := even_agree_nontrivial (by omega : 2*k≤m) (by omega : 1≤k)
  rcases johnson_sandwich_primitive hm hk EvenAgree even_agree_equivalence col with small|large
  · exact ne ((small a b).mp hab)
  · exact ncd (large c d)

end Cameron.VertexAut

