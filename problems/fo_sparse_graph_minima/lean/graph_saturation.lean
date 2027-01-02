module

public import problems.fo_sparse_graph_minima.lean.simple_graph_periodicity

/-! Ordinary (non-induced) graph saturation by a finite family of actual simple graphs. -/

@[expose] public section

noncomputable section

namespace FiniteFO

/-- A forbidden graph consists of its order and its actual labelled simple graph. -/
abbrev ForbiddenGraph := Σ n : ℕ, SimpleGraph (Fin n)

def ForbiddenGraph.pattern (H : ForbiddenGraph) : Pattern := by
  classical
  exact ⟨H.1, fun i j => decide (H.2.Adj i j)⟩

/-- A subgraph copy need only preserve edges, not nonedges. -/
def NoninducedCopy {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : H →g G, Function.Injective f

theorem copyOf_forbiddenGraph {V : Type*} (G : SimpleGraph V) (H : ForbiddenGraph) :
    CopyOf G.Adj H.pattern ↔ NoninducedCopy H.2 G := by
  classical
  constructor
  · rintro ⟨f,hf,hadj⟩
    exact ⟨⟨f, fun h => hadj _ _ (decide_eq_true h)⟩,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,hf,fun _ _ h => f.map_adj (of_decide_eq_true h)⟩

def FamilyFree {V : Type*} (Fs : List ForbiddenGraph) (G : SimpleGraph V) : Prop :=
  ∀ H ∈ Fs, ¬ NoninducedCopy H.2 G

/-- Adding any missing edge creates an ordinary, not necessarily induced, forbidden subgraph. -/
def GraphFamilySaturated {V : Type*} (Fs : List ForbiddenGraph) (G : SimpleGraph V) : Prop :=
  FamilyFree Fs G ∧ ∀ u v, u ≠ v → ¬ G.Adj u v →
    ∃ H ∈ Fs, NoninducedCopy H.2 (G ⊔ SimpleGraph.edge u v)

private theorem adj_add_edge {V : Type*} (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (fun x y => G.Adj x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) = (G ⊔ SimpleGraph.edge u v).Adj := by
  funext x y
  apply propext
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩
    · exact Or.inr ⟨Or.inr ⟨rfl,rfl⟩,hne.symm⟩
  · rintro (h | ⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h

/-- The saturation sentence has exactly the source's ordinary subgraph semantics. -/
theorem denotes_graphFamilySaturation {V : Type*} (G : SimpleGraph V) (Fs : List ForbiddenGraph) :
    Denotes G.Adj (satSentence (Fs.map ForbiddenGraph.pattern)) EmptyAssignment ↔
      GraphFamilySaturated Fs G := by
  rw [denotes_saturation]
  constructor
  · rintro ⟨hfree,hsat⟩
    refine ⟨?_,?_⟩
    · intro H hH hcopy
      exact hfree H.pattern (List.mem_map.mpr ⟨H,hH,rfl⟩) ((copyOf_forbiddenGraph G H).mpr hcopy)
    · intro u v huv hn
      obtain ⟨P,hP,hcopy⟩ := hsat u v huv hn
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hP
      rw [adj_add_edge G huv] at hcopy
      exact ⟨H,hH,(copyOf_forbiddenGraph _ _).mp hcopy⟩
  · rintro ⟨hfree,hsat⟩
    refine ⟨?_,?_⟩
    · intro P hP hcopy
      obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hP
      exact hfree H hH ((copyOf_forbiddenGraph G H).mp hcopy)
    · intro u v huv hn
      obtain ⟨H,hH,hcopy⟩ := hsat u v huv hn
      refine ⟨H.pattern,List.mem_map.mpr ⟨H,hH,rfl⟩,?_⟩
      rw [adj_add_edge G huv]
      exact (copyOf_forbiddenGraph _ _).mpr hcopy

/-- For a fixed finite family, the actual graph-saturation minima obey sparse periodicity. -/
theorem simpleGraph_finite_family_saturation_periodicity (Fs : List ForbiddenGraph) :
    SparsePeriodicity (fun _ G => GraphFamilySaturated Fs G) := by
  simpa only [denotes_graphFamilySaturation] using
    simpleGraph_FO_sparse_periodicity (satSentence (Fs.map ForbiddenGraph.pattern))

/-- When all forbidden graphs have at least one edge, a saturation minimum exists at every order,
including order zero. The definition of saturation does not require the family to be nonempty. -/
theorem exists_minimum_saturated (Fs : List ForbiddenGraph)
    (hpos : ∀ H ∈ Fs, 0 < edgeCount H.2) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), MinimumGraph (fun _ G => GraphFamilySaturated Fs G) G := by
  classical
  have hbot : FamilyFree Fs (⊥ : SimpleGraph (Fin n)) := by
    intro H hH hcopy
    obtain ⟨f,_⟩ := hcopy
    have hb : H.2 = ⊥ := by
      ext i j
      exact ⟨fun h => f.map_adj h, fun h => h.elim⟩
    have hp := hpos H hH
    rw [hb, edgeCount_eq_edgeFinset, SimpleGraph.edgeFinset_bot] at hp
    simp at hp
  let free := Finset.univ.filter (FamilyFree Fs : SimpleGraph (Fin n) → Prop)
  have hfree : free.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbot⟩⟩
  obtain ⟨G,hG,hmax⟩ := free.exists_max_image edgeCount hfree
  have hsat : GraphFamilySaturated Fs G := by
    refine ⟨(Finset.mem_filter.mp hG).2,?_⟩
    intro u v huv hn
    by_contra h
    push Not at h
    have hfree' : G ⊔ SimpleGraph.edge u v ∈ free := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hle := hmax _ hfree'
    have hlt : edgeCount G < edgeCount (G ⊔ SimpleGraph.edge u v) := by
      rw [edgeCount_eq_edgeFinset,edgeCount_eq_edgeFinset]
      exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono (G.lt_sup_edge u v huv hn))
    exact (not_lt_of_ge hle) hlt
  let sat := Finset.univ.filter (GraphFamilySaturated Fs : SimpleGraph (Fin n) → Prop)
  have hs : sat.Nonempty := ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsat⟩⟩
  obtain ⟨H,hH,hmin⟩ := sat.exists_min_image edgeCount hs
  exact ⟨H,(Finset.mem_filter.mp hH).2,fun H' hH' => hmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH'⟩)⟩

end FiniteFO
