module

public import problems.dfpp_circular_reconfiguration.lean.half_core
public import problems.dfpp_circular_reconfiguration.lean.frozen_reflection

/-! Faces of regular polygon configurations and a constant eight-vertex obstruction for any real quarter-gap split. -/

@[expose] public section


namespace PiecewiseRamsey
open PiecewiseRamseyFinite (edge graph patterns)

/-- The ordered four vertices of a raw list used by the checker. -/
theorem edge_eq {q : ℕ} (a b c d : Fin q) :
    edge q [a.val,b.val,c.val,d.val] = {a,b,c,d} := by
  ext i
  simp [PiecewiseRamseyFinite.mem_edge, Fin.ext_iff]

theorem raw_pattern {q a b c : ℕ} {E : Finset (Fin q)}
    (h : E ∈ graph q (patterns q a b c)) :
    ∃ (x g h : ℕ), x < q ∧ (g,h) ∈ [(a,b),(a,c),(b,a),(b,c),(c,a),(c,b)] ∧
      E = edge q [x,(x+g)%q,(x+g+h)%q,(x+q/2)%q] := by
  rw [graph,List.mem_toFinset,List.mem_map] at h
  obtain ⟨e,he,rfl⟩ := h
  rw [patterns,List.mem_flatMap] at he
  obtain ⟨x,hx,I⟩ := he
  rw [List.mem_map] at I
  obtain ⟨⟨g,h⟩,V,rfl⟩ := I
  exact ⟨x,g,h,List.mem_range.mp hx,V,rfl⟩

private theorem frac_mod_add_ediv (q n : ℕ) (Q : 0 < (q:ℝ)) :
    ((n%q:ℕ):ℝ)/(q:ℝ)+((n/q:ℕ):ℝ) = (n:ℝ)/(q:ℝ) := by
  have E : ((n%q:ℕ):ℝ)+(q:ℝ)*((n/q:ℕ):ℝ)=n := by exact_mod_cast Nat.mod_add_div n q
  field_simp
  linarith only [E]

private theorem pair_gap_order {q a b c g h : ℕ}
    (gh : (g,h) ∈ [(a,b),(a,c),(b,a),(b,c),(c,a),(c,b)]) :
    ∃ w : ℝ, Gaps3 ((a:ℝ)/q) ((b:ℝ)/q) ((c:ℝ)/q) ((g:ℝ)/q) ((h:ℝ)/q) w := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at gh
  rcases gh with G|G|G|G|G|G <;> obtain ⟨rfl,rfl⟩ := G
  · exact ⟨_,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨_,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))⟩
  · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))⟩

private theorem rational_faces {q a b c : ℕ} (qp : 0 < q) (even : 2*(q/2)=q)
    (E : Finset (Fin q)) (Ee : E ∈ graph q (patterns q a b c)) :
    Face gridPos ((a:ℝ)/q) ((b:ℝ)/q) ((c:ℝ)/q) E := by
  obtain ⟨x,g,h,xq,gh,rfl⟩ := raw_pattern Ee
  let i : Fin q := ⟨x,xq⟩
  let j : Fin q := ⟨(x+g)%q,Nat.mod_lt _ qp⟩
  let k : Fin q := ⟨(x+g+h)%q,Nat.mod_lt _ qp⟩
  let l : Fin q := ⟨(x+q/2)%q,Nat.mod_lt _ qp⟩
  have Q : 0 < (q:ℝ) := by exact_mod_cast qp
  obtain ⟨w,W⟩ := pair_gap_order (q:=q) gh
  refine ⟨i,j,k,l,(g:ℝ)/q,(h:ℝ)/q,w,((x+g)/q:ℕ),((x+g+h)/q:ℕ),((x+q/2)/q:ℕ),
    edge_eq i j k l,W,?_,?_,?_⟩
  · change (((x+g)%q:ℕ):ℝ)/(q:ℝ)+(((x+g)/q:ℕ):ℝ)=(x:ℝ)/q+(g:ℝ)/q
    rw [frac_mod_add_ediv q _ Q,Nat.cast_add,add_div]
  · change (((x+g+h)%q:ℕ):ℝ)/(q:ℝ)+(((x+g+h)/q:ℕ):ℝ)=(x:ℝ)/q+(g:ℝ)/q+(h:ℝ)/q
    rw [frac_mod_add_ediv q _ Q,Nat.cast_add,Nat.cast_add,add_div,add_div]
  · change (((x+q/2)%q:ℕ):ℝ)/(q:ℝ)+(((x+q/2)/q:ℕ):ℝ)=(x:ℝ)/q+1/2
    rw [frac_mod_add_ediv q _ Q,Nat.cast_add,add_div]
    congr 1
    have H : (2:ℝ)*((q/2:ℕ):ℝ)=(q:ℝ) := by exact_mod_cast even
    apply (div_eq_iff (ne_of_gt Q)).2
    linarith only [H]

theorem half_near_from_rational_core {q a b c : ℕ} (qp : 0 < q) (even : 2*(q/2)=q)
    (cert : ∀ w : Fin q → Bool, Proper (graph q (patterns q a b c)) w →
      ∃ core, FrozenCore (graph q (patterns q a b c)) w core) :
    HalfNear ((a:ℝ)/q) ((b:ℝ)/q) ((c:ℝ)/q) := by
  apply half_near_from_frozen (H:=graph q (patterns q a b c))
  · use edge q [0,a%q,(a+b)%q,(q/2)%q]
    apply PiecewiseRamseyFinite.edge_mem_graph q
    apply List.mem_flatMap.mpr
    refine ⟨0,List.mem_range.mpr qp,List.mem_map.mpr ?_⟩
    exact ⟨(a,b),by simp,by simp⟩
  · exact rational_faces qp even
  · exact cert

end PiecewiseRamsey


namespace PiecewiseRamsey
open PiecewiseRamseyFinite (edge graph patterns)

noncomputable def continuumPos (a : ℝ) (i : Fin 8) : ℝ :=
  ((i.val/2:ℕ):ℝ)/4 + if i.val%2=0 then 0 else a

private theorem continuum_raw_face (a b : ℝ) {x g h : ℕ} (x8 : x < 8)
    (u v w : ℝ) (G : Gaps3 a b (1/4) u v w)
    (J : continuumPos a ⟨(x+g)%8,Nat.mod_lt _ (by decide)⟩+(((x+g)/8:ℕ):ℝ)=
        continuumPos a ⟨x,x8⟩+u)
    (K : continuumPos a ⟨(x+g+h)%8,Nat.mod_lt _ (by decide)⟩+(((x+g+h)/8:ℕ):ℝ)=
        continuumPos a ⟨x,x8⟩+u+v)
    (L : continuumPos a ⟨(x+4)%8,Nat.mod_lt _ (by decide)⟩+(((x+4)/8:ℕ):ℝ)=
        continuumPos a ⟨x,x8⟩+1/2) :
    Face (continuumPos a) a b (1/4) (edge 8 [x,(x+g)%8,(x+g+h)%8,(x+4)%8]) := by
  let i : Fin 8 := ⟨x,x8⟩
  let j : Fin 8 := ⟨(x+g)%8,Nat.mod_lt _ (by decide)⟩
  let k : Fin 8 := ⟨(x+g+h)%8,Nat.mod_lt _ (by decide)⟩
  let l : Fin 8 := ⟨(x+4)%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨i,j,k,l,u,v,w,((x+g)/8:ℕ),((x+g+h)/8:ℕ),((x+4)/8:ℕ),edge_eq i j k l,G,
    ?_,?_,?_⟩ <;> push_cast <;> assumption

theorem continuum_faces {a b : ℝ} (hab : a+b=1/4)
    (E : Finset (Fin 8)) (EE : E ∈ graph 8 (patterns 8 1 1 2)) :
    Face (continuumPos a) a b (1/4) E := by
  obtain ⟨x,g,h,x8,gh,rfl⟩ := raw_pattern EE
  have pair : (g=1 ∧ h=1) ∨ (g=1 ∧ h=2) ∨ (g=2 ∧ h=1) := by
    simpa [or_assoc,or_left_comm,or_comm] using gh
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals interval_cases x
  · apply continuum_raw_face a b (by decide : 0 < 8) a b (1/4) (Or.inl ⟨rfl,rfl,rfl⟩) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 1 < 8) b a (1/4) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 2 < 8) a b (1/4) (Or.inl ⟨rfl,rfl,rfl⟩) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 3 < 8) b a (1/4) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 4 < 8) a b (1/4) (Or.inl ⟨rfl,rfl,rfl⟩) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 5 < 8) b a (1/4) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 6 < 8) a b (1/4) (Or.inl ⟨rfl,rfl,rfl⟩) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 7 < 8) b a (1/4) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 0 < 8) a (1/4) b (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 1 < 8) b (1/4) a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 2 < 8) a (1/4) b (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 3 < 8) b (1/4) a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 4 < 8) a (1/4) b (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 5 < 8) b (1/4) a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 6 < 8) a (1/4) b (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 7 < 8) b (1/4) a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 0 < 8) (1/4) a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) 
    all_goals norm_num [continuumPos]
  · apply continuum_raw_face a b (by decide : 1 < 8) (1/4) b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 2 < 8) (1/4) a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) 
    all_goals norm_num [continuumPos]
  · apply continuum_raw_face a b (by decide : 3 < 8) (1/4) b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 4 < 8) (1/4) a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) 
    all_goals norm_num [continuumPos]
  · apply continuum_raw_face a b (by decide : 5 < 8) (1/4) b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 6 < 8) (1/4) a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])
  · apply continuum_raw_face a b (by decide : 7 < 8) (1/4) b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,rfl⟩)))))) 
    all_goals first | (norm_num [continuumPos]; done) | (norm_num [continuumPos]; linarith only [hab])

theorem half_near_from_continuum_core {a b : ℝ} (hab : a+b=1/4)
    (cert : ∀ w : Fin 8 → Bool, Proper (graph 8 (patterns 8 1 1 2)) w →
      ∃ core, FrozenCore (graph 8 (patterns 8 1 1 2)) w core) :
    HalfNear a b (1/4) := by
  apply half_near_from_frozen (H:=graph 8 (patterns 8 1 1 2))
  · use edge 8 [0,1,2,4]
    apply PiecewiseRamseyFinite.edge_mem_graph 8
    decide +kernel
  · exact continuum_faces hab
  · exact cert

end PiecewiseRamsey


namespace PiecewiseRamsey
open PiecewiseRamseyFinite (edge graph patterns)

/-- Addition of `k` positions on a positive cyclic grid. -/
def natRotate {q : ℕ} (qp : 0 < q) (k : ℕ) (i : Fin q) : Fin q :=
  ⟨(i.val+k)%q,Nat.mod_lt _ qp⟩

private theorem modular_commute (q x d k : ℕ) :
    (((x+d)%q)+k)%q = (((x+k)%q)+d)%q := by
  calc
    (((x+d)%q)+k)%q = (x+d+k)%q := by
      nth_rw 1 [Nat.add_mod ((x+d)%q) k q]
      rw [Nat.mod_mod]
      exact (Nat.add_mod (x+d) k q).symm
    _ = (x+k+d)%q := by congr 1; omega
    _ = (((x+k)%q)+d)%q := by
      conv_rhs => rw [Nat.add_mod]
      rw [Nat.mod_mod]
      exact Nat.add_mod (x+k) d q

theorem patterns_nat_rotate {q a b c : ℕ} (qp : 0 < q) (k : ℕ)
    (E : Finset (Fin q)) (Ee : E ∈ graph q (patterns q a b c)) :
    E.image (natRotate qp k) ∈ graph q (patterns q a b c) := by
  obtain ⟨x,g,h,xq,gh,rfl⟩ := raw_pattern Ee
  let x' := (x+k)%q
  have xq' : x'<q := Nat.mod_lt _ qp
  let F' := edge q [x',(x'+g)%q,(x'+g+h)%q,(x'+q/2)%q]
  have Fm : F' ∈ graph q (patterns q a b c) := by
    apply PiecewiseRamseyFinite.edge_mem_graph q
    apply List.mem_flatMap.mpr
    refine ⟨x',List.mem_range.mpr xq',List.mem_map.mpr ?_⟩
    exact ⟨(g,h),gh,rfl⟩
  have first : edge q [x,(x+g)%q,(x+g+h)%q,(x+q/2)%q] =
      {⟨x,xq⟩,⟨(x+g)%q,Nat.mod_lt _ qp⟩,⟨(x+g+h)%q,Nat.mod_lt _ qp⟩,
        ⟨(x+q/2)%q,Nat.mod_lt _ qp⟩} :=
        edge_eq (q:=q) ⟨x,xq⟩ ⟨(x+g)%q,Nat.mod_lt _ qp⟩
          ⟨(x+g+h)%q,Nat.mod_lt _ qp⟩ ⟨(x+q/2)%q,Nat.mod_lt _ qp⟩
  have last : F' = {⟨x',xq'⟩,⟨(x'+g)%q,Nat.mod_lt _ qp⟩,
      ⟨(x'+g+h)%q,Nat.mod_lt _ qp⟩,⟨(x'+q/2)%q,Nat.mod_lt _ qp⟩} :=
        edge_eq (q:=q) ⟨x',xq'⟩ ⟨(x'+g)%q,Nat.mod_lt _ qp⟩
          ⟨(x'+g+h)%q,Nat.mod_lt _ qp⟩ ⟨(x'+q/2)%q,Nat.mod_lt _ qp⟩
  have comm (d : ℕ) : natRotate qp k ⟨(x+d)%q,Nat.mod_lt _ qp⟩ =
      ⟨(x'+d)%q,Nat.mod_lt _ qp⟩ := Fin.ext (modular_commute q x d k)
  have ex : (edge q [x,(x+g)%q,(x+g+h)%q,(x+q/2)%q]).image (natRotate qp k)=F' := by
    rw [first,last]
    simp only [Finset.image_insert,Finset.image_singleton]
    rw [show natRotate qp k ⟨x,xq⟩=⟨x',xq'⟩ from rfl,comm g,comm (q/2)]
    rw [Nat.add_assoc x g h,comm (g+h),Nat.add_assoc x' g h]
  rwa [ex]

end PiecewiseRamsey
