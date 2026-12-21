module

public import problems.fo_sparse_graph_minima.lean.logic

/-! Sparse periodicity for first-order properties of finite undirected graphs. -/

@[expose] public section

namespace FiniteFO

open SparseProfiles

theorem fo_lower_envelope (F : Formula 0) {α : Type*} (asComponent : α → Component 0)
    (edges : α → ℕ) (hbase : ∀ a, (asComponent a).size ≤ edges a+1) :
    ∃ (Ws : Finset Line) (N B : ℕ),
      let v := fun a => (asComponent a).size
      let A := fun L : List α => Evaluates F (L.map asComponent)
      (∀ w ∈ Ws, 0 < w.1 ∧ ∀ n ≥ N, n%w.1=w.2.1 →
        ∃ L, A L ∧ vCount v L=n ∧ total v edges w.1 L=w.2.2) ∧
      (∀ L, A L → N≤vCount v L → vCount edges L + B < vCount v L →
        ∃ w ∈ Ws, vCount v L % w.1=w.2.1 ∧ w.2.2≤total v edges w.1 L) := by
  let v := fun a => (asComponent a).size
  let A := fun L : List α => Evaluates F (L.map asComponent)
  let q := F.rank
  let col := fun a => colour q (asComponent a)
  have hf (L R : List α) (h : ∀ b, profile (q+1) col L b=profile (q+1) col R b)
      (hL : A L) : A R := by
    refine (formula_agrees F q _ _ le_rfl (fun b => ?_)).mp hL
    have he (W : List α) : profile (q+1) (colour q) (W.map asComponent) b = profile (q+1) col W b := by
      simp only [profile,nColor,List.countP_map,Function.comp_def,col]
    rw [he,he]
    exact h b
  obtain ⟨Ws,N,hW⟩ := finite_lower_envelope v edges col (q+1) A hbase hf
  exact ⟨Ws,N,(q+1)*Fintype.card (Obs q 0),hW⟩

end FiniteFO

namespace FiniteFO

open SparseProfiles

theorem eventual_sparse_periodicity (F : Formula 0) {α : Type*}
    (asComponent : α → Component 0) (edges : α → ℕ)
    (hbase : ∀ a, (asComponent a).size ≤ edges a+1) :
    ∃ (M N B : ℕ), 0 < M ∧ ∀ c : Fin M,
      let v := fun a => (asComponent a).size
      let A := fun L : List α => Evaluates F (L.map asComponent)
      (∀ L, A L → N ≤ vCount v L → vCount v L % M=c.1 → vCount v L≤vCount edges L+B) ∨
      ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N, n % M=c.1 →
        ∃ L, A L ∧ vCount v L=n ∧
          (r:ℤ)*(vCount edges L : ℤ)-((r:ℤ)-1)*n=z ∧ vCount edges L+B<n ∧
          ∀ L', A L' → vCount v L'=n → vCount edges L≤vCount edges L' := by
  obtain ⟨Ws,N,B,hW,hL⟩ := fo_lower_envelope F asComponent edges hbase
  obtain ⟨M,N',hM,hP⟩ := periodic_from_envelope _ _ _ Ws N B hW hL
  refine ⟨M,N',B,hM,fun c => ?_⟩
  rcases hP c with hh | ⟨r,z,hr,hr'⟩
  · exact .inl hh
  · refine .inr ⟨r,z,hr,fun n hn hc => ?_⟩
    obtain ⟨L,hL,hLn,hLt,hsmall,hmin⟩ := hr' n hn hc
    exact ⟨L,hL,hLn,by simpa only [weight_identity,hLn] using hLt,hsmall,hmin⟩

end FiniteFO

namespace FiniteFO

open SparseProfiles

structure ConnectedGraph where
  size : ℕ
  pos : 0 < size
  adj : Fin size → Fin size → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false
  cut : ∀ S : Finset (Fin size), S.Nonempty → S ≠ Finset.univ →
    ∃ x ∈ S, ∃ y ∉ S, adj x y = true

def inside (G : ConnectedGraph) (S : Finset (Fin G.size)) : Finset (Fin G.size × Fin G.size) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ G.adj p.1 p.2 = true

def ConnectedGraph.edges (G : ConnectedGraph) : ℕ := (inside G Finset.univ).card

theorem ConnectedGraph.vertex_le_edges (G : ConnectedGraph) : G.size ≤ G.edges+1 := by
  classical
  have grow (j : ℕ) (hj : j+1≤G.size) :
      ∃ S : Finset (Fin G.size), S.card=j+1 ∧ j≤(inside G S).card := by
    induction j with
    | zero => exact ⟨{⟨0,G.pos⟩},by simp⟩
    | succ j ih =>
      obtain ⟨S,hS,hcount⟩ := ih (by omega)
      have hn : S.Nonempty := Finset.card_pos.mp (by omega)
      have hpr : S ≠ Finset.univ := by
        intro he
        rw [he,Finset.card_univ,Fintype.card_fin] at hS
        omega
      obtain ⟨x,hx,y,hy,hed⟩ := G.cut S hn hpr
      let S' := insert y S
      have hxy : x≠y := fun e => hy (e ▸ hx)
      have hmemx : x ∈ S' := Finset.mem_insert_of_mem hx
      have hmemy : y ∈ S' := Finset.mem_insert_self _ _
      have hnew : ∃ p ∈ inside G S', p ∉ inside G S := by
        rcases lt_or_gt_of_ne hxy with hh | hh
        · exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmemx,hmemy,hh,hed⟩,
            fun h => hy ((Finset.mem_filter.mp h).2.2.1)⟩
        · exact ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmemy,hmemx,hh,(G.symm y x).trans hed⟩,
            fun h => hy ((Finset.mem_filter.mp h).2.1)⟩
      obtain ⟨p,hp,hpn⟩ := hnew
      have hs : insert p (inside G S) ⊆ inside G S' := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · obtain ⟨_,h₁,h₂,hlt,he⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,Finset.mem_insert_of_mem h₁,Finset.mem_insert_of_mem h₂,hlt,he⟩
      have hh := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hpn] at hh
      refine ⟨S',?_,by omega⟩
      change (insert y S).card = _
      rw [Finset.card_insert_of_notMem hy,hS]
  obtain ⟨S,_,hh⟩ := grow (G.size-1) (by have := G.pos; omega)
  have hlo : (inside G S).card ≤ G.edges := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨_,_,_,hlt,he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,Finset.mem_univ _,hlt,he⟩
  have := G.pos
  omega

def ConnectedGraph.component (G : ConnectedGraph) : Component 0 :=
  ⟨G.size,G.adj,fun i => Fin.elim0 i⟩

theorem graph_sparse_periodicity (F : Formula 0) :
    ∃ (M N B : ℕ), 0 < M ∧ ∀ c : Fin M,
      let v := ConnectedGraph.size
      let e := ConnectedGraph.edges
      let A := fun L : List ConnectedGraph => Evaluates F (L.map ConnectedGraph.component)
      (∀ L, A L → N ≤ vCount v L → vCount v L % M=c.1 → vCount v L≤vCount e L+B) ∨
      ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N, n % M=c.1 →
        ∃ L, A L ∧ vCount v L=n ∧
          (r:ℤ)*(vCount e L : ℤ)-((r:ℤ)-1)*n=z ∧ vCount e L+B<n ∧
          ∀ L', A L' → vCount v L'=n → vCount e L≤vCount e L' :=
  eventual_sparse_periodicity F ConnectedGraph.component ConnectedGraph.edges ConnectedGraph.vertex_le_edges

end FiniteFO
