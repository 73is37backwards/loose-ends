module
public import problems.erdos_renyi_sos_diameter_four.lean.Defs
public import problems.erdos_renyi_sos_diameter_four.lean.Layers
public import Mathlib.Tactic.Push
@[expose] public section

namespace ERSDiameterFour
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def coreVertices : Set V := {v | 2≤G.degree v}
instance coreDecidablePred : DecidablePred (· ∈ coreVertices G) := fun v=>inferInstanceAs (Decidable (2≤G.degree v))
instance coreFintype : Fintype (coreVertices G) := Fintype.ofFinset (univ.filter fun v=>2≤G.degree v) (by simp [coreVertices])
def coreGraph : SimpleGraph (coreVertices G) := G.induce (coreVertices G)
instance coreDecidableRel : DecidableRel (coreGraph G).Adj := fun u v=>inferInstanceAs (Decidable (G.Adj (u:V) (v:V)))
noncomputable def leafParents : Finset (coreVertices G) := by
  classical
  exact univ.filter (fun v => ∃ ℓ:V,G.Adj v ℓ ∧ G.degree ℓ=1)

omit [DecidableEq V] in
theorem mem_leafParents {v : coreVertices G} : v∈leafParents G ↔ ∃ ℓ:V,G.Adj v ℓ ∧ G.degree ℓ=1 := by
  classical
  simp [leafParents]

omit [DecidableEq V] in
theorem leaf_unique {l u v : V} (hl:G.degree l≤1) (hu:G.Adj l u) (hv:G.Adj l v) : u=v := by
  have h : (G.neighborFinset l).card≤1 := by simpa using hl
  exact Finset.card_le_one.mp h _ ((G.mem_neighborFinset _ _).mpr hu) _ ((G.mem_neighborFinset _ _).mpr hv)

omit [DecidableEq V] in
theorem internal_core {u v w:V} {p:G.Walk u v} (hp:p.IsPath) (hwu:w≠u) (hwv:w≠v) (hw:w∈p.support) : w∈coreVertices G := by
  by_contra hn
  have hd : G.degree w≤1 := by simp [coreVertices] at hn; omega
  exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hwu hwv
    (by intro a ha b hb; exact leaf_unique G hd ha hb) hw

theorem short_path {k:ℕ} (hG:Admissible k G) (u v:V) :
    ∃p:G.Walk u v,p.IsPath ∧ p.length≤4 := by
  obtain ⟨p,hp⟩:=hG.2.2.2 u v
  exact ⟨p.bypass,p.bypass_isPath,p.length_bypass_le_length.trans hp⟩

omit [DecidableEq V] in
theorem degree_pos {k:ℕ} (hG:Admissible k G) (_hk:60≤k) (v:V) : 0<G.degree v := by
  have hc : 1<Fintype.card V := by rw [hG.1]; omega
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hc
  exact (admissible_connected hG).preconnected.degree_pos_of_nontrivial v

theorem distant_vertex {k:ℕ} (hG:Admissible k G) (hk:60≤k) (u:V) : ∃ z,3≤G.dist u z := by
  by_contra hn
  push Not at hn
  have hb : reachBall G {u} 2=univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨p,hp⟩:=(admissible_connected hG).exists_walk_length_eq_dist u z
    exact (ball_mono G {u} (show p.length≤2 by rw[hp]; have:=hn z; omega)) (walk_mem_ball G p (mem_singleton_self u))
  have hbound:=ball_two_card G (show 0<k by omega) hG.2.1 u
  rw [hb,card_univ,hG.1] at hbound
  have he : k*(k-1)+k=k*k := by rw [←Nat.mul_succ]; congr 1; omega
  rw [pow_two] at hbound
  omega

omit [DecidableEq V] in
theorem core_nonempty {k:ℕ} (hG:Admissible k G) (hk:60≤k) : Nonempty (coreVertices G) := by
  obtain ⟨v,hv⟩:=hG.2.2.1
  exact ⟨⟨v,by change 2≤G.degree v; omega⟩⟩

theorem core_diameter {k:ℕ} (hG:Admissible k G) (u v:coreVertices G) :
    ∃p:(coreGraph G).Walk u v,p.length≤4 := by
  obtain ⟨p,hp,hl⟩:=short_path G hG u v
  have hs : ∀w∈p.support,w∈coreVertices G := by
    intro w hw
    by_cases hwu:w=(u:V)
    · simp [hwu]
    by_cases hwv:w=(v:V)
    · simp [hwv]
    exact internal_core G hp hwu hwv hw
  let q := p.induce (coreVertices G) hs
  have hq : q.length=p.length := Walk.length_induce hs
  exact ⟨q,hq.le.trans hl⟩

theorem leaf_neighbor_core {k:ℕ} (hG:Admissible k G) (hk:60≤k) {l u:V}
    (hl:G.degree l=1) (ha:G.Adj l u) : u∈coreVertices G := by
  obtain ⟨z,hz⟩:=distant_vertex G hG hk l
  have hzl : l≠z := by intro h; subst z; simp at hz
  have hzu : u≠z := by intro h; subst z; rw[dist_eq_one_iff_adj.mpr ha] at hz; omega
  obtain ⟨p,hp,hlen⟩:=short_path G hG l z
  obtain ⟨w,haw,q,rfl⟩:=p.exists_eq_cons_of_ne hzl
  have hwu : w=u := leaf_unique G (by omega) haw ha
  subst w
  exact internal_core G hp ha.ne.symm hzu (by simp)

theorem core_min_degree {k:ℕ} (hG:Admissible k G) (hk:60≤k) (x:coreVertices G) : 2≤(coreGraph G).degree x := by
  by_contra hn
  have hxlow : (coreGraph G).degree x≤1 := by omega
  have hxc : 2≤G.degree x := x.property
  have hl : ∃l:V,G.Adj x l ∧ G.degree l=1 := by
    by_contra hh
    push Not at hh
    have hs : G.neighborSet x⊆coreVertices G := by
      intro l ha
      change 2≤G.degree l
      have hp:=degree_pos G hG hk l
      have := hh l ha
      omega
    have he:=G.degree_induce_of_neighborSet_subset (v:=x) hs
    change (coreGraph G).degree x=G.degree x at he
    omega
  obtain ⟨l,hxl,hl⟩:=hl
  obtain ⟨z,hz⟩:=distant_vertex G hG hk x
  have hxz : (x:V)≠z := by intro h; rw [←h,dist_self] at hz; omega
  obtain ⟨p,hp,hplen⟩:=short_path G hG x z
  obtain ⟨y,hxy,q,rfl⟩:=p.exists_eq_cons_of_ne hxz
  have hyz : y≠z := by intro h; subst z; rw[dist_eq_one_iff_adj.mpr hxy] at hz; omega
  have hyc : y∈coreVertices G := internal_core G hp hxy.ne.symm hyz (by simp)
  let Y : coreVertices G := ⟨y,hyc⟩
  have hXY : (coreGraph G).Adj x Y := hxy
  obtain ⟨w,hw⟩:=distant_vertex G hG hk y
  have hwx : w≠(x:V) := by intro h; subst w; rw[dist_eq_one_iff_adj.mpr hxy.symm] at hw; omega
  have hwa : ¬G.Adj x w := by
    intro ha
    have hdist:=G.dist_le (Walk.cons hxy.symm (Walk.cons ha Walk.nil))
    simp at hdist
    omega
  have hlw : l≠w := by intro h; subst w; exact hwa hxl
  obtain ⟨p',hp',hlen⟩:=short_path G hG l w
  obtain ⟨a,hal,q',rfl⟩:=p'.exists_eq_cons_of_ne hlw
  have ha : a=(x:V) := leaf_unique G (by omega) hal hxl.symm
  subst a
  obtain ⟨b,hxb,q'',rfl⟩:=q'.exists_eq_cons_of_ne hwx.symm
  have hbw : b≠w := by intro h; subst b; exact hwa hxb
  have hbl : b≠l := by
    intro h; subst b
    have hn' := hp'.support_nodup
    simp at hn'
  have hbc : b∈coreVertices G := internal_core G hp' hbl hbw (by simp)
  let B : coreVertices G:=⟨b,hbc⟩
  have hXB : (coreGraph G).Adj x B := hxb
  have hBY := leaf_unique (coreGraph G) hxlow hXB hXY
  have hby : b=y := congrArg Subtype.val hBY
  subst b
  have hdist := G.dist_le q''
  simp at hlen
  omega

theorem parent_close {k:ℕ} (hG:Admissible k G) (s t:coreVertices G)
    (hs:s∈leafParents G) (ht:t∈leafParents G) (hne:s≠t) :
    (coreGraph G).Adj s t ∨ ∃w,(coreGraph G).Adj s w ∧ (coreGraph G).Adj t w := by
  obtain ⟨l,hsl,hl⟩:=(mem_leafParents G).mp hs
  obtain ⟨l',htl',hl'⟩:=(mem_leafParents G).mp ht
  have hst : (s:V)≠(t:V) := fun h=>hne (Subtype.ext h)
  have hll' : l≠l' := by
    intro h; subst l'
    exact hst (leaf_unique G (by omega) hsl.symm htl'.symm)
  obtain ⟨p,hp,hplen⟩:=short_path G hG l l'
  obtain ⟨a,hal,q,rfl⟩:=p.exists_eq_cons_of_ne hll'
  have ha : a=(s:V) := leaf_unique G (by omega) hal hsl.symm
  subst a
  have hl's : l'≠(s:V) := by
    intro h
    have hc : 2≤G.degree s := s.property
    rw [h] at hl'
    omega
  obtain ⟨b,hbl,q',hq⟩:=q.reverse.exists_eq_cons_of_ne hl's
  have hb : b=(t:V) := leaf_unique G (by omega) hbl htl'.symm
  subst b
  have hlen : q'.length≤2 := by
    have he:=congrArg Walk.length hq
    simp at he hplen
    omega
  let r := q'.reverse.bypass
  have hrlen : r.length≤2 := (q'.reverse.length_bypass_le_length).trans (by simpa using hlen)
  have hrpath : r.IsPath := q'.reverse.bypass_isPath
  obtain ⟨w,hsw,r',hr⟩:=r.exists_eq_cons_of_ne hst
  by_cases hwt : w=(t:V)
  · left
    simpa [hwt,coreGraph] using hsw
  · have hwc : w∈coreVertices G := internal_core G hrpath hsw.ne.symm hwt (by rw [hr]; simp)
    let W : coreVertices G:=⟨w,hwc⟩
    right
    refine ⟨W,hsw,?_⟩
    obtain ⟨b,hwb,r'',rfl⟩:=r'.exists_eq_cons_of_ne hwt
    have he' := congrArg Walk.length hr
    change r.length = r''.length+1+1 at he'
    have hzero : r''.length=0 := by omega
    have he : b=(t:V) := r''.eq_of_length_eq_zero hzero
    subst b
    exact hwb.symm

end
end ERSDiameterFour
