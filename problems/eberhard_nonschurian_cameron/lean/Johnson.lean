module

public import problems.eberhard_nonschurian_cameron.lean.Orbital
public import Mathlib.Data.Finset.Powerset

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Johnson
variable {m k : ℕ}

abbrev Vertex (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

def dist (x y : Vertex m k) : Fin (k+1) :=
  ⟨(x.1 \ y.1).card, by have := Finset.card_le_card (Finset.sdiff_subset (s := x.1) (t := y.1)); omega⟩

theorem dist_symm (x y : Vertex m k) : dist x y = dist y x := by
  apply Fin.ext
  exact Finset.card_sdiff_comm (x.2.trans y.2.symm)

def marks (x y : Vertex m k) (t : Fin m) : Bool × Bool :=
  (decide (t ∈ x.1), decide (t ∈ y.1))

theorem mark_card_formula (x y : Vertex m k) (b c : Bool) :
    Fintype.card {i : Fin m // marks x y i = (b,c)} =
      match b,c with
      | true,true => k - (dist x y).val
      | true,false => (dist x y).val
      | false,true => (dist x y).val
      | false,false => m - (k + (dist x y).val) := by
  let xy := x.1 ∩ y.1
  have hc : xy.card + (dist x y).val = k := by
    change (x.1 ∩ y.1).card + (x.1 \ y.1).card = k
    rw [Finset.card_inter_add_card_sdiff,x.2]
  have huni : (x.1 ∪ y.1).card = k + (dist x y).val := by
    have hu := Finset.card_union_add_card_inter x.1 y.1
    change (x.1 ∪ y.1).card + xy.card = _ at hu
    rw [x.2,y.2] at hu; omega
  rw [Fintype.card_subtype]
  cases b <;> cases c
  · have eq : Finset.univ.filter (fun i => marks x y i = (false,false)) =
        Finset.univ \ (x.1 ∪ y.1) := by ext z; simp [marks,not_or]
    rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,huni]
  · have eq : Finset.univ.filter (fun i => marks x y i = (false,true)) = y.1 \ x.1 := by
      ext z; simp [marks,and_comm]
    rw [eq]; exact congrArg Fin.val (dist_symm y x)
  · have eq : Finset.univ.filter (fun i => marks x y i = (true,false)) = x.1 \ y.1 := by
      ext z; simp [marks]
    rw [eq]; rfl
  · have eq : Finset.univ.filter (fun i => marks x y i = (true,true)) = xy := by
      ext z; simp [marks,xy]
    rw [eq]; change xy.card = k - (dist x y).val; omega

def onVertex (e : Equiv.Perm (Fin m)) : Equiv.Perm (Vertex m k) where
  toFun := fun x => ⟨x.1.map e.toEmbedding, by simpa using x.2⟩
  invFun := fun x => ⟨x.1.map e.symm.toEmbedding, by simpa using x.2⟩
  left_inv := by intro x; apply Subtype.ext; ext i; simp
  right_inv := by intro x; apply Subtype.ext; ext i; simp

theorem dist_onVertex (e : Equiv.Perm (Fin m)) (x y : Vertex m k) :
    dist (onVertex e x) (onVertex e y) = dist x y := by
  apply Fin.ext
  change ((x.1.map _ \ y.1.map _)).card = _
  rw [← Finset.map_sdiff, Finset.card_map]
  rfl

theorem pair_homogeneous : Orbital.PairHomogeneous (dist (m := m) (k := k)) := by
  intro x y x' y' hd
  classical
  have sizes (t : Bool × Bool) : Fintype.card {z // marks x y z = t} =
      Fintype.card {z // marks x' y' z = t} := by
    rcases t with ⟨b,c⟩
    rw [mark_card_formula,mark_card_formula,hd]
  let f := fun t => Fintype.equivOfCardEq (sizes t)
  let e := Equiv.ofFiberEquiv f
  have he (z : Fin m) : marks x' y' (e z) = marks x y z := Equiv.ofFiberEquiv_map f z
  refine ⟨onVertex e,?_,?_,dist_onVertex e⟩
  · apply Subtype.ext; ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    change e w ∈ x.1.map e.toEmbedding ↔ e w ∈ x'.1
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
    have h := congrArg Prod.fst (he w)
    simpa [marks] using h.symm
  · apply Subtype.ext; ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    change e w ∈ y.1.map e.toEmbedding ↔ e w ∈ y'.1
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply]
    have h := congrArg Prod.snd (he w)
    simpa [marks] using h.symm

/-- Every Johnson distance occurs, including both endpoints. -/
theorem dist_exists (hm : 2*k ≤ m) (j : Fin (k+1)) :
    ∃ x y : Vertex m k, dist x y = j := by
  classical
  have hmk : k ≤ (Finset.univ : Finset (Fin m)).card := by simp; omega
  obtain ⟨X,_,hX⟩ := Finset.exists_subset_card_eq hmk
  have hin : k-j.val ≤ X.card := by omega
  have hout : j.val ≤ ((Finset.univ : Finset (Fin m)) \ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]; omega
  obtain ⟨Y,hYX,hY⟩ := Finset.exists_subset_card_eq hin
  obtain ⟨Z,hZX,hZ⟩ := Finset.exists_subset_card_eq hout
  have dis : Disjoint X Z := Finset.disjoint_left.mpr fun i hi hz =>
    (Finset.mem_sdiff.mp (hZX hz)).2 hi
  have hYZ : (Y ∪ Z).card = k := by
    rw [Finset.card_union_of_disjoint (dis.mono_left hYX),hY,hZ]; omega
  refine ⟨⟨X,hX⟩,⟨Y ∪ Z,hYZ⟩,Fin.ext ?_⟩
  change (X \ (Y ∪ Z)).card = j.val
  have eq : X \ (Y ∪ Z) = X \ Y := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Finset.disjoint_left.mp dis h.1⟩⟩
  rw [eq,Finset.card_sdiff_of_subset hYX,hY,hX]; omega

/-- A representative pair for the usual Johnson relation of distance j. -/
noncomputable def representative (hm : 2*k ≤ m) (j : Fin (k+1)) : Vertex m k × Vertex m k :=
  ((dist_exists hm j).choose, (dist_exists hm j).choose_spec.choose)

theorem dist_representative (hm : 2*k ≤ m) (j : Fin (k+1)) :
    dist (representative hm j).1 (representative hm j).2 = j :=
  (dist_exists hm j).choose_spec.choose_spec

noncomputable def intersection (hm : 2*k ≤ m) (a b j : Fin (k+1)) : ℝ :=
  Orbital.twoCount dist a b (representative hm j).1 (representative hm j).2

/-- The eigenmatrix for this explicit Johnson family exists; no tabulated
Johnson polynomial, spectral formula, or character premise is assumed. -/
theorem johnson_characters (hm : 2*k ≤ m) :
    ∃ M N : Matrix (Fin (k+1)) (Fin (k+1)) ℝ, N * M = 1 ∧ ∀ i a b,
      (∑ j, M i j * intersection hm a b j) = M i a * M i b :=
  Orbital.characters_of_orbital dist pair_homogeneous dist_symm
    (representative hm) (dist_representative hm)

end Cameron.Johnson

