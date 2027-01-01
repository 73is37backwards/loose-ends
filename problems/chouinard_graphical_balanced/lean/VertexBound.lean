module
public import problems.chouinard_graphical_balanced.lean.Matching
public import problems.chouinard_graphical_balanced.lean.Transfer
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

noncomputable def isoVerts {n} (T : Graph n) : Finset (Fin n) :=
  univ \ graphVertices T

theorem mem_isoVerts {n} {T : Graph n} {v : Fin n} :
    v ∈ isoVerts T ↔ ∀ e∈T, v∉e.val := by
  simp [isoVerts, graphVertices, not_exists]

theorem iso_card {n} (T : Graph n) : n-2*T.card ≤ (isoVerts T).card := by
  have hc := graphVertices_card T
  rw [isoVerts,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem iso_avoids {n} {T : Graph n} {U : Finset (Fin n)}
    (hU : U ⊆ isoVerts T) : ∀ e∈T, e∉incident U := by
  intro e he hm
  obtain ⟨v,hv,hve⟩ := mem_biUnion.mp hm
  exact (mem_isoVerts.mp (hU hv) e he) (mem_filter.mp hve).2

theorem iso_adj_uniform {n t lam} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {T B : Graph n} (hB : B∈D)
    (hTB : T⊆B) (ht : T.card=t) (hlarge : lam+1 < (isoVerts T).card)
    {v u w : Fin n} (hu : u∈isoVerts T) (hw : w∈isoVerts T)
    (hvu : Adj B v u) (hvw : v≠w) : Adj B v w := by
  by_contra hn
  let U := (isoVerts T).erase v
  have hcard : lam < U.card := by
    by_cases hv : v∈isoVerts T
    · have hc := card_erase_add_one hv
      change lam < ((isoVerts T).erase v).card
      omega
    · simp [U,erase_eq_of_notMem hv]
      omega
  have huU : u∈U := mem_erase.mpr ⟨Ne.symm (adj_ne hvu),hu⟩
  have hwU : w∈U := mem_erase.mpr ⟨Ne.symm hvw,hw⟩
  have hvU : v∉U := by simp [U]
  have h := local_orbit_count des hB hTB ht hvU huU hwU hvu hn
      (iso_avoids (erase_subset _ _))
  omega

theorem iso_clique {n t lam} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {T B : Graph n} (hB : B∈D)
    (hTB : T⊆B) (ht : T.card=t) (hlarge : lam+1 < (isoVerts T).card)
    (hex : ∃ e∈B, e.val ⊆ isoVerts T) : cliqueEdges (isoVerts T) ⊆ B := by
  obtain ⟨e,he,hI⟩ := hex
  obtain ⟨v,u,hvu,hev⟩ := card_eq_two.mp e.property
  have hv : v∈isoVerts T := hI (by simp [hev])
  have hu : u∈isoVerts T := hI (by simp [hev])
  intro f hf
  obtain ⟨x,y,hxy,hf'⟩ := card_eq_two.mp f.property
  have hx : x∈isoVerts T := mem_cliqueEdges.mp hf (by simp [hf'])
  have hy : y∈isoVerts T := mem_cliqueEdges.mp hf (by simp [hf'])
  have hbase : Adj B v u := ⟨e,he,hev⟩
  have hxy' : Adj B x y := by
    by_cases h : x=v
    · subst x
      exact iso_adj_uniform des hB hTB ht hlarge hu hy hbase hxy
    · have hax : Adj B v x := iso_adj_uniform des hB hTB ht hlarge hu hx hbase (Ne.symm h)
      exact iso_adj_uniform des hB hTB ht hlarge hv hy (adj_symm.mp hax) hxy
  obtain ⟨g,hg,hg'⟩ := hxy'
  exact (Subtype.ext (hg'.trans hf'.symm) : g=f) ▸ hg

/-- A large isolated clique exceeds the universal linear bound on block excess. -/
theorem no_iso_edge {n t lam} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {T B : Graph n} (hB : B∈D)
    (hTB : T⊆B) (ht : T.card=t) (hn : 4*t+16*(lam+3) ≤ n) :
    ¬ ∃ e∈B, e.val ⊆ isoVerts T := by
  intro hex
  let w := (isoVerts T).card
  have hw := iso_card T
  rw [ht] at hw
  change n-2*t≤w at hw
  have hlarge : lam+1<w := by omega
  have hcl := iso_clique des hB hTB ht hlarge hex
  have h1 := card_le_card hcl
  rw [card_cliqueEdges] at h1
  change w.choose 2 ≤ B.card at h1
  have h2 := local_excess_bound des hB
  have hwm : 2*w≥n := by omega
  have hwc : 4*(lam+3)≤w-1 := by omega
  have hmul := Nat.mul_le_mul_left w hwc
  have hh : w*(2*(lam+3)) ≤ w.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0<2)]
    calc
      w*(2*(lam+3))*2 = w*(4*(lam+3)) := by ring
      _ ≤ w*(w-1) := hmul
  have hh2 := Nat.mul_le_mul_right (lam+3) hwm
  have hh3 : n*(lam+3)≤w*(2*(lam+3)) := by
    calc
      n*(lam+3) ≤ (2*w)*(lam+3) := hh2
      _ = _ := by ring
  have hnm : n*(lam+3) = (lam+2)*n+n := by ring
  omega

/-- A star on the specified leaves. -/
noncomputable def starFrom {n} (v : Fin n) (L : Finset (Fin n)) (hv : v∉L) : Graph n :=
  L.attach.map {
    toFun := fun x => ⟨{v,x.val},by
      have hne : v≠x.val := fun h => hv (h ▸ x.property)
      simp [hne]⟩
    inj' := by
      intro x y he
      apply Subtype.ext
      have hh := congrArg Subtype.val he
      change ({v,x.val}:Finset (Fin n))={v,y.val} at hh
      have hm : x.val ∈ ({v,y.val}:Finset (Fin n)) := by rw [←hh]; simp
      rcases (show x.val=v ∨ x.val=y.val by simpa using hm) with h|h
      · exact (hv (h ▸ x.property)).elim
      · exact h }

theorem starFrom_spec {n} (v : Fin n) (L : Finset (Fin n)) (hv : v∉L) :
    (starFrom v L hv).card=L.card ∧
    ∀ e∈starFrom v L hv, ∃ x∈L, e.val={v,x} := by
  constructor
  · simp [starFrom]
  · intro e he
    unfold starFrom at he
    obtain ⟨x,_,rfl⟩ := mem_map.mp he
    exact ⟨x.val,x.property,rfl⟩

/-- For a block not concentrated at a single vertex, no edge can
touch a vertex isolated in any t-edge test graph contained in the block. -/
theorem no_iso_touch {n t lam} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) {B : Graph n} (hB : B∈D)
    (hdisj : ∀ v : Fin n, ∃ f∈B, v∉f.val)
    {T : Graph n} (hTB : T⊆B) (ht : T.card=t) (hn : 4*t+16*(lam+3) ≤ n)
    {e : Edge n} (he : e∈B) : ∀ u∈e.val, u∉isoVerts T := by
  intro u hu hI
  obtain ⟨a,b,hab,heab⟩ := card_eq_two.mp e.property
  have huv : ∃ v, Adj B v u := by
    rcases (show u=a ∨ u=b by simpa [heab] using hu) with rfl|rfl
    · exact ⟨b,e,he,heab.trans (pair_comm _ _)⟩
    · exact ⟨a,e,he,heab⟩
  obtain ⟨v,hvu⟩ := huv
  have hv : v∉isoVerts T := by
    intro hvI
    obtain ⟨g,hg,hgu⟩ := hvu
    apply no_iso_edge des hB hTB ht hn
    refine ⟨g,hg,?_⟩
    rw [hgu]
    intro x hx
    rcases (show x=v ∨ x=u by simpa using hx) with rfl|rfl
    · exact hvI
    · exact hI
  obtain ⟨f,hf,hfv⟩ := hdisj v
  let W := isoVerts T \ f.val
  have hw := iso_card T
  rw [ht] at hw
  have hcard : t≤W.card := by
    have hc := card_sdiff_add_card_inter (isoVerts T) f.val
    have hi := card_le_card (inter_subset_right : isoVerts T ∩ f.val ⊆ f.val)
    have hf2 := f.property
    change t≤(isoVerts T \ f.val).card
    omega
  obtain ⟨L,hLW,hL⟩ := exists_subset_card_eq hcard
  have hvL : v∉L := fun hm => hv (mem_sdiff.mp (hLW hm)).1
  let S := starFrom v L hvL
  have hS : S.card=t := (starFrom_spec v L hvL).1.trans hL
  have hSB : S⊆B := by
    intro g hg
    obtain ⟨x,hx,hgx⟩ := (starFrom_spec v L hvL).2 g hg
    have hxI := (mem_sdiff.mp (hLW hx)).1
    have hvx : v≠x := fun h => hvL (h.symm ▸ hx)
    have hlarge : lam+1<(isoVerts T).card := by omega
    obtain ⟨g',hg',heq⟩ := iso_adj_uniform des hB hTB ht hlarge hI hxI hvu hvx
    exact (Subtype.ext (heq.trans hgx.symm) : g'=g) ▸ hg'
  apply no_iso_edge des hB hSB hS hn
  refine ⟨f,hf,?_⟩
  intro x hx
  apply mem_isoVerts.mpr
  intro g hg hgx
  obtain ⟨y,hy,heq⟩ := (starFrom_spec v L hvL).2 g hg
  rw [heq] at hgx
  rcases (show x=v ∨ x=y by simpa using hgx) with rfl|rfl
  · exact hfv hx
  · exact (mem_sdiff.mp (hLW hy)).2 hx

theorem pairEdge_disjoint {n t} (p : Fin t × Fin 2 ↪ Fin n)
    {i j : Fin t} (hij : i≠j) :
    Disjoint (pairEdge p i).val (pairEdge p j).val := by
  apply disjoint_left.mpr
  intro x hx hy
  change x∈({p (i,0),p (i,1)} : Finset (Fin n)) at hx
  change x∈({p (j,0),p (j,1)} : Finset (Fin n)) at hy
  rcases (show x=p (i,0) ∨ x=p (i,1) by simpa using hx) with h|h <;>
    rcases (show x=p (j,0) ∨ x=p (j,1) by simpa using hy) with h'|h' <;>
      exact hij (congrArg Prod.fst (p.injective (h.symm.trans h')))

theorem vertex_linear_bound {n t lam : ℕ} {D : Finset (Graph n)}
    (hD : NontrivialGraphicalDesign n t lam D) (ht : 2≤t) (hlam : 0<lam)
    (_hN : t≤n.choose 2) : n < 4*t+16*(lam+3) := by
  by_contra! hn
  let p := pairEmb (show 2*t≤n by omega)
  let T : Graph n := univ.map (pairEdge p)
  have hT : T.card=t := by simp [T]
  obtain ⟨B,hBm⟩ := card_pos.mp (show 0<(D.filter (T⊆·)).card by rw [hD.strength T hT]; exact hlam)
  obtain ⟨hB,hTB⟩ := mem_filter.mp hBm
  have hdisj : ∀ v : Fin n, ∃ f∈B, v∉f.val := by
    intro v
    let i : Fin t := ⟨0,by omega⟩
    let j : Fin t := ⟨1,by omega⟩
    have hij : i≠j := by intro h; have hh := congrArg Fin.val h; simp [i,j] at hh
    have hi : pairEdge p i∈T := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hj : pairEdge p j∈T := mem_map.mpr ⟨j,mem_univ _,rfl⟩
    by_cases h : v∈(pairEdge p i).val
    · exact ⟨pairEdge p j,hTB hj,fun h' => (disjoint_left.mp (pairEdge_disjoint p hij)) h h'⟩
    · exact ⟨pairEdge p i,hTB hi,h⟩
  have hb := (hD.blockSize B hB).1
  obtain ⟨g,hg,hgT⟩ := exists_mem_notMem_of_card_lt_card (show T.card<B.card by omega)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<g.val.card by rw [g.property]; decide)
  have huI := no_iso_touch hD hB hdisj hTB hT hn hg u hu
  have huS : u∈graphVertices T := by simpa [isoVerts] using huI
  obtain ⟨d,hdT,hud⟩ := mem_biUnion.mp huS
  have hdg : d≠g := fun h => hgT (h ▸ hdT)
  have hns : ¬d.val⊆g.val := by
    intro he
    apply hdg
    apply Subtype.ext
    apply eq_of_subset_of_card_le he
    rw [d.property,g.property]
  obtain ⟨v,hvd,hvg⟩ := not_subset.mp hns
  let S := insert g (T.erase d)
  have hgE : g∉T.erase d := fun h => hgT (mem_erase.mp h).2
  have hSc : S.card=t := by rw [show S=insert g (T.erase d) from rfl,card_insert_of_notMem hgE, card_erase_add_one hdT,hT]
  have hSB : S⊆B := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact hg
    · exact hTB (mem_erase.mp he).2
  have hvI : v∈isoVerts S := by
    apply mem_isoVerts.mpr
    intro e he hve
    rcases mem_insert.mp he with rfl|he
    · exact hvg hve
    · obtain ⟨hed,heT⟩ := mem_erase.mp he
      obtain ⟨i,_,rfl⟩ := mem_map.mp hdT
      obtain ⟨j,_,rfl⟩ := mem_map.mp heT
      have hji : j≠i := fun h => hed (congrArg (pairEdge p) h)
      exact disjoint_left.mp (pairEdge_disjoint p hji) hve hvd
  exact no_iso_touch hD hB hdisj hSB hSc hn (hTB hdT) v hvd hvI

end Chouinard
