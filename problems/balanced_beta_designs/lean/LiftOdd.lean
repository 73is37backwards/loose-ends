module

public import problems.balanced_beta_designs.lean.Profile
public import Mathlib.Data.Finset.Option

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped Classical BigOperators
noncomputable section

omit [DecidableEq α] in
/-- Split an actual graph walk at its prescribed first length. -/
theorem walk_split {W : Finset α} {m n t : ℕ} {x y : Finset α}
    (hx : x∈verts W m) (h : Walk W m (n+t) x y) :
    ∃ z∈verts W m, Walk W m n x z ∧ Walk W m t z y := by
  induction n generalizing x with
  | zero => exact ⟨x,hx,rfl,by simpa using h⟩
  | succ n ih =>
    rw [show n+1+t=(n+t)+1 by omega] at h
    obtain ⟨v,hv,hdis,hrest⟩:=h
    obtain ⟨z,hz,hfirst,hlast⟩:=ih hv hrest
    exact ⟨z,hz,⟨v,hv,hdis,hfirst⟩,hlast⟩

theorem near_odd_symm {W : Finset α} {m R : ℕ} (hW : W.card=2*m+1) (hR:0<R)
    {x y : Finset α} (hx : x∈verts W m) (hy : y∈verts W m) :
    NearOdd W m R x y ↔ NearOdd W m R y x := by
  rw [near_odd_iff hW hR hx hy,near_odd_iff hW hR hy hx,
    dist_symm ((mem_verts.mp hx).2.trans (mem_verts.mp hy).2.symm),Finset.inter_comm x y]

/-- A walk of length at most twice the packing radius would give a shared
midpoint of two perfect-code balls, contradicting uniqueness. -/
theorem perfect_odd_no_short_walk {W : Finset α} {m R : ℕ} {P : Family α}
    (hR:0<R) (h : PerfectOdd W m R P) {x y : Finset α}
    (hx : x∈P) (hy : y∈P) (hne : x≠y) {n t : ℕ}
    (hn:n≤2*R-1) (ht:t≤2*R-1) : ¬Walk W m (n+t) x y := by
  intro H
  obtain ⟨z,hz,hfirst,hlast⟩:=walk_split (h.2.1 hx) H
  have hzx : NearOdd W m R z x := (near_odd_symm h.1 hR (h.2.1 hx) hz).mp ⟨n,hn,hfirst⟩
  have hzy : NearOdd W m R z y := ⟨t,ht,hlast⟩
  obtain ⟨c,hc,hu⟩:=h.2.2 z hz
  exact hne ((hu x ⟨hx,hzx⟩).trans (hu y ⟨hy,hzy⟩).symm)

/-- The two inequalities needed for the antipodal Johnson lift are
consequences of genuine disjointness-graph walks. -/
theorem perfect_odd_separation {W : Finset α} {m R : ℕ} {P : Family α}
    (hR:0<R) (h : PerfectOdd W m R P) {x y : Finset α}
    (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    2*R≤dist x y ∧ 2*R-1≤(x∩y).card := by
  constructor
  · by_contra! hsmall
    have H := (walk_even h.1 (2*R-1) (h.2.1 hx) (h.2.1 hy)).mpr (by omega : dist x y≤2*R-1)
    rw [show 2*(2*R-1)=(2*R-1)+(2*R-1) by omega] at H
    exact perfect_odd_no_short_walk hR h hx hy hne le_rfl le_rfl H
  · by_contra! hsmall
    have H := (walk_odd h.1 (2*R-2) (h.2.1 hx) (h.2.1 hy)).mpr (by omega : (x∩y).card≤2*R-2)
    rw [show 2*(2*R-2)+1=(2*R-1)+(2*R-2) by omega] at H
    exact perfect_odd_no_short_walk hR h hx hy hne le_rfl (by omega) H

private theorem family_pair {P : Family α} (hn:2≤P.card) : ∃ x∈P,∃ y∈P,x≠y := by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<P.card)
  have he : 0<(P.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩:=Finset.card_pos.mp he
  exact ⟨x,hx,y,(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1.symm⟩

/-- A nontrivial code forces the required host diameter. -/
theorem perfect_odd_parameter {W : Finset α} {k R : ℕ} {P : Family α}
    (hR:0<R) (h : PerfectOdd W (k-1) R P) (hn:2≤P.card) : 2*R<k := by
  obtain ⟨x,hx,y,hy,hne⟩:=family_pair hn
  have H := (perfect_odd_separation hR h hx hy hne).1
  have hle := Finset.card_le_card (show x\y⊆x from Finset.sdiff_subset)
  rw [(mem_verts.mp (h.2.1 hx)).2] at hle
  change dist x y≤k-1 at hle
  omega

/-- The two antipodal representatives of each odd-graph center. -/
def liftOdd (W : Finset α) (p : α) (P : Family α) : Family α :=
  P.image (fun c=>insert p c) ∪ P.image (fun c=>(insert p W)\insert p c)

theorem mem_liftOdd {W : Finset α} {p : α} {P : Family α} {B : Finset α} :
    B∈liftOdd W p P ↔ ∃ c∈P,B=insert p c ∨ B=(insert p W)\insert p c := by
  unfold liftOdd
  rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (⟨c,hc,he⟩|⟨c,hc,he⟩)
    · exact ⟨c,hc,Or.inl he.symm⟩
    · exact ⟨c,hc,Or.inr he.symm⟩
  · rintro ⟨c,hc,he|he⟩
    · exact Or.inl ⟨c,hc,he.symm⟩
    · exact Or.inr ⟨c,hc,he.symm⟩

private theorem lift_ground_card {W : Finset α} {k : ℕ} {p : α}
    (hk:0<k) (hW:W.card=2*(k-1)+1) (hp:p∉W) : (insert p W).card=2*k := by
  rw [Finset.card_insert_of_notMem hp,hW]; omega

private theorem lift_plus_vertex {W : Finset α} {k : ℕ} {p : α}
    (hk:0<k) (hp:p∉W) {c : Finset α} (hc:c∈verts W (k-1)) :
    insert p c∈verts (insert p W) k := by
  obtain ⟨hsub,hc⟩:=mem_verts.mp hc
  exact mem_verts.mpr ⟨by intro a ha; rcases Finset.mem_insert.mp ha with rfl|ha; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (hsub ha),
    by rw [Finset.card_insert_of_notMem (fun h=>hp (hsub h)),hc]; omega⟩

private theorem lift_plus_dist {p : α} {x y : Finset α} (hx:p∉x) (_hy:p∉y) :
    dist (insert p x) (insert p y)=dist x y := by
  unfold dist
  congr 1
  ext a
  simp only [Finset.mem_sdiff,Finset.mem_insert]
  constructor
  · rintro ⟨he,hne⟩
    rcases he with he|ha
    · exact (hne (Or.inl he)).elim
    · exact ⟨ha,fun hy=>hne (Or.inr hy)⟩
  · rintro ⟨ha,hny⟩
    exact ⟨Or.inr ha,by rintro (he|hy); exact hx (he ▸ ha); exact hny hy⟩

private theorem dist_to_compl {U X Y : Finset α} (hX:X⊆U) :
    dist X (U\Y)=(X∩Y).card := by
  unfold dist
  congr 1
  ext a
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  exact ⟨fun h=>⟨h.1,by by_contra hh;exact h.2 ⟨hX h.1,hh⟩⟩,by tauto⟩

private theorem insert_inter_card {p : α} {x y : Finset α} (hp:p∉x) :
    (insert p x∩insert p y).card=(x∩y).card+1 := by
  have E : insert p x∩insert p y=insert p (x∩y) := by ext a; simp; tauto
  rw [E,Finset.card_insert_of_notMem (fun h=>hp (Finset.mem_inter.mp h).1)]

/-- All lifted centers have the balanced weight k. -/
theorem liftOdd_subset {W : Finset α} {k R : ℕ} {P : Family α} {p : α}
    (hk:0<k) (h : PerfectOdd W (k-1) R P) (hp:p∉W) :
    liftOdd W p P⊆verts (insert p W) k := by
  intro B hB
  obtain ⟨c,hc,he|he⟩:=mem_liftOdd.mp hB
  · rw [he]
    exact lift_plus_vertex hk hp (h.2.1 hc)
  · rw [he]
    exact complement_vertex (lift_ground_card hk h.1 hp) (lift_plus_vertex hk hp (h.2.1 hc))

/-- Distinct lifted representatives are separated by at least 2R in Johnson distance. -/
theorem liftOdd_separation {W : Finset α} {k R : ℕ} {P : Family α} {p : α}
    (hR:0<R) (h : PerfectOdd W (k-1) R P) (hn:2≤P.card) (hp:p∉W) :
    ∀ B∈liftOdd W p P,∀ D∈liftOdd W p P,B≠D→2*R≤dist B D := by
  have hkbig:=perfect_odd_parameter hR h hn
  have hk : 0<k := by omega
  intro B hB D hD hne
  obtain ⟨x,hx,hxrep⟩:=mem_liftOdd.mp hB
  obtain ⟨y,hy,hyrep⟩:=mem_liftOdd.mp hD
  have hxv:=lift_plus_vertex hk hp (h.2.1 hx)
  have hyv:=lift_plus_vertex hk hp (h.2.1 hy)
  have hxp : p∉x := fun hmem=>hp ((mem_verts.mp (h.2.1 hx)).1 hmem)
  have hyp : p∉y := fun hmem=>hp ((mem_verts.mp (h.2.1 hy)).1 hmem)
  have hcross : 2*R≤dist (insert p x) ((insert p W)\insert p y) := by
    rw [dist_to_compl (mem_verts.mp hxv).1,insert_inter_card hxp]
    by_cases hxy:x=y
    · rw [hxy,Finset.inter_self,(mem_verts.mp (h.2.1 hy)).2]; omega
    · have H:=(perfect_odd_separation hR h hx hy hxy).2
      omega
  rcases hxrep with e1|e1 <;> rcases hyrep with e2|e2
  · have hxy : x≠y := fun he=>hne (e1.trans (he ▸ e2.symm))
    rw [e1,e2,lift_plus_dist hxp hyp]
    exact (perfect_odd_separation hR h hx hy hxy).1
  · rw [e1,e2]; exact hcross
  · rw [dist_symm ((mem_verts.mp (liftOdd_subset hk h hp hB)).2.trans (mem_verts.mp (liftOdd_subset hk h hp hD)).2.symm),e1,e2]
    rw [dist_to_compl (mem_verts.mp hyv).1,insert_inter_card hyp,Finset.inter_comm y x]
    rw [dist_to_compl (mem_verts.mp hxv).1,insert_inter_card hxp] at hcross
    exact hcross
  · have hxy : y≠x := fun he=>hne (e1.trans (he.symm ▸ e2.symm))
    rw [e1,e2,complement_dist (mem_verts.mp hxv).1 (mem_verts.mp hyv).1,lift_plus_dist hyp hxp]
    exact (perfect_odd_separation hR h hy hx hxy).1

/-- Antipodal representatives have twice the original number of centers. -/
theorem liftOdd_card {W : Finset α} {k R : ℕ} {P : Family α} {p : α}
    (hk:0<k) (h : PerfectOdd W (k-1) R P) (hp:p∉W) :
    (liftOdd W p P).card=2*P.card := by
  have hp0 (c : Finset α) (hc:c∈P) : p∉c := fun hmem=>hp ((mem_verts.mp (h.2.1 hc)).1 hmem)
  have hi : Set.InjOn (fun c : Finset α=>insert p c) P := by
    intro x hx y hy he
    simpa [hp0 x hx,hp0 y hy] using congrArg (fun c:Finset α=>c.erase p) he
  have hci : Set.InjOn (fun c : Finset α=>(insert p W)\insert p c) P := by
    intro x hx y hy he
    apply hi hx hy
    have H := congrArg (fun c:Finset α=>(insert p W)\c) he
    rw [complement_invol (mem_verts.mp (lift_plus_vertex hk hp (h.2.1 hx))).1,
      complement_invol (mem_verts.mp (lift_plus_vertex hk hp (h.2.1 hy))).1] at H
    exact H
  have hd : Disjoint (P.image (fun c=>insert p c)) (P.image (fun c=>(insert p W)\insert p c)) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h1
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp h2
    have H : p∈(insert p W)\insert p y := he.symm ▸ Finset.mem_insert_self p x
    exact (Finset.mem_sdiff.mp H).2 (Finset.mem_insert_self _ _)
  rw [liftOdd,Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hi,Finset.card_image_of_injOn hci]
  omega

/-- The balanced cap-size identity, by Pascal multiplicative identities. -/
theorem phi_Psi_mul (k R : ℕ) (hk:0<k) : k*phi k R=(k+1)*Psi k R := by
  unfold phi Psi
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have H1:=Nat.choose_mul_succ_eq (k-1) j
  rw [show k-1+1=k by omega] at H1
  have H2:=Nat.choose_mul_succ_eq k (j+1)
  rw [show k+1-(j+1)=k-j by omega] at H2
  calc
    _ = ((k-1).choose j*k)*(k+1).choose (j+1) := by ring
    _ = (k.choose j*(k-j))*(k+1).choose (j+1) := by rw [H1]
    _ = k.choose j*((k+1).choose (j+1)*(k-j)) := by ring
    _ = _ := by rw [←H2]; ring

/-- A separation of 2R prevents a lower cap from being covered twice. -/
theorem cap_at_most_one {U : Finset α} {k R : ℕ} {C : Family α}
    (hC:C⊆verts U k) (hsep:∀ B∈C,∀ D∈C,B≠D→2*R≤dist B D)
    (hk:0<k) (hR:R≤k) {X : Finset α} (hX:X∈verts U (k-1)) :
    (C.filter (fun B=>k-R≤(X∩B).card)).card≤1 := by
  rw [Finset.card_le_one]
  intro B hB D hD
  obtain ⟨hBC,hBi⟩:=Finset.mem_filter.mp hB
  obtain ⟨hDC,hDi⟩:=Finset.mem_filter.mp hD
  by_contra hne
  have hS:=hsep B hBC D hDC hne
  have hI:=dist_inter B D
  rw [(mem_verts.mp (hC hBC)).2] at hI
  have hu : (X∩B)∪(X∩D)⊆X := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hui := Finset.card_le_card hu
  rw [(mem_verts.mp hX).2] at hui
  have hi : (X∩B)∩(X∩D)⊆B∩D := by
    intro x hx; simp only [Finset.mem_inter] at *; tauto
  have hic := Finset.card_le_card hi
  have HE := Finset.card_union_add_card_inter (X∩B) (X∩D)
  omega

private theorem cap_existsUnique_of_count {C : Family α} {X : Finset α} {k R : ℕ}
    (h : (C.filter (fun B=>k-R≤(X∩B).card)).card=1) :
    ∃! B, B∈C ∧ k-R≤(X∩B).card := by
  obtain ⟨B,hB⟩:=Finset.card_eq_one.mp h
  have he : B∈C.filter (fun B=>k-R≤(X∩B).card) := by rw [hB]; simp
  refine ⟨B,Finset.mem_filter.mp he,?_⟩
  intro D hD
  have H : D∈C.filter (fun B=>k-R≤(X∩B).card) := Finset.mem_filter.mpr hD
  rw [hB,Finset.mem_singleton] at H
  exact H

/-- Literal graph perfect code implies the balanced beta(R) cap partition.
Rather than assuming coverage for lower subsets containing the puncture,
we prove it by exact double counting and the separation just established. -/
theorem perfect_odd_lift_beta {W : Finset α} {k R : ℕ} {P : Family α} {p : α}
    (hR:0<R) (h:PerfectOdd W (k-1) R P) (hn:2≤P.card) (hp:p∉W) :
    Beta (insert p W) k R (liftOdd W p P) ∧ Nontrivial (liftOdd W p P) := by
  let U:=insert p W
  let C:=liftOdd W p P
  have hkbig := perfect_odd_parameter hR h hn
  have hk : 0<k := by omega
  have hU : U.card=2*k := lift_ground_card hk h.1 hp
  have hC : C⊆verts U k := liftOdd_subset hk h hp
  have hsep : ∀ B∈C,∀ D∈C,B≠D→2*R≤dist B D := liftOdd_separation hR h hn hp
  have hcard : C.card=2*P.card := liftOdd_card hk h hp
  have hball := odd_sphere_count hR (by omega : 2*R≤k) h
  have hmul := phi_Psi_mul k R hk
  have hbin := Nat.choose_mul_succ_eq (2*k-1) (k-1)
  rw [show 2*k-1+1=2*k by omega,show 2*k-(k-1)=k+1 by omega] at hbin
  have htot : (2*k).choose (k-1)=C.card*Psi k R := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<k+1)
    calc
      _ = (2*k-1).choose (k-1)*(2*k) := by rw [hbin]; ring
      _ = P.card*phi k R*(2*k) := by rw [hball]
      _ = (2*P.card)*(k*phi k R) := by ring
      _ = (k+1)*(C.card*Psi k R) := by rw [hmul,hcard]; ring
  refine ⟨⟨hU,hC,hsep,?_⟩,?_⟩
  · have hsum : ∑ X∈verts U (k-1), (C.filter (fun B=>k-R≤(X∩B).card)).card = (verts U (k-1)).card := by
      calc
        _ = ∑ B∈C, ((verts U (k-1)).filter (fun X=>k-R≤(X∩B).card)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
        _ = C.card*Psi k R := by
          rw [Finset.sum_congr rfl (fun B hB=>beta_hit_card hU (hC hB) (by omega) hk)]
          simp [mul_comm]
        _ = _ := by rw [←htot]; simp [verts,hU]
    have hcap (X : Finset α) (hX:X∈verts U (k-1)) : (C.filter (fun B=>k-R≤(X∩B).card)).card≤1 :=
      cap_at_most_one hC hsep hk (by omega) hX
    intro X hX
    apply cap_existsUnique_of_count (C:=C) (X:=X) (k:=k) (R:=R)
    by_contra! hz
    have hzero : (C.filter (fun B=>k-R≤(X∩B).card)).card=0 := by
      have H:=hcap X hX
      omega
    have H := Finset.sum_lt_sum (s:=verts U (k-1)) (f:=fun X=>(C.filter (fun B=>k-R≤(X∩B).card)).card)
      (g:=fun _=>1) hcap ⟨X,hX,by rw [hzero]; decide⟩
    rw [hsum] at H
    simp at H
  · obtain ⟨x,hx,y,hy,hne⟩:=family_pair hn
    have hxp : p∉x := fun hmem=>hp ((mem_verts.mp (h.2.1 hx)).1 hmem)
    have hyp : p∉y := fun hmem=>hp ((mem_verts.mp (h.2.1 hy)).1 hmem)
    refine ⟨insert p x,mem_liftOdd.mpr ⟨x,hx,Or.inl rfl⟩,
      insert p y,mem_liftOdd.mpr ⟨y,hy,Or.inl rfl⟩,?_,?_⟩
    · intro he
      exact hne (by simpa [hxp,hyp] using congrArg (fun c:Finset α=>c.erase p) he)
    · exact Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩⟩

/-- Embed an existing finite odd graph in a fresh-point ambient set; actual
walk-nearness is preserved by the exact distance formula. -/
theorem perfectOdd_map {β : Type*} [DecidableEq β] (f : α↪β)
    {W : Finset α} {m R : ℕ} {P : Family α} (hR:0<R) (h:PerfectOdd W m R P) :
    PerfectOdd (W.map f) m R (P.map (Finset.mapEmbedding f).toEmbedding) := by
  let e := (Finset.mapEmbedding f).toEmbedding
  have hverts : verts (W.map f) m=(verts W m).map e := Finset.powersetCard_map f m W
  have hW : (W.map f).card=2*m+1 := by rw [Finset.card_map,h.1]
  have hmap (x : Finset α) (hx:x∈verts W m) : x.map f∈verts (W.map f) m := by
    rw [hverts]
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  have hnear (x y : Finset α) (hx:x∈verts W m) (hy:y∈verts W m) :
      NearOdd (W.map f) m R (x.map f) (y.map f) ↔ NearOdd W m R x y := by
    rw [near_odd_iff hW hR (hmap x hx) (hmap y hy),near_odd_iff h.1 hR hx hy]
    simp [dist,←Finset.map_sdiff,←Finset.map_inter]
  refine ⟨hW,?_,?_⟩
  · rw [hverts]
    exact Finset.map_subset_map.mpr h.2.1
  · intro X hX
    rw [hverts] at hX
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hX
    obtain ⟨c,hc,huniq⟩:=h.2.2 x hx
    refine ⟨c.map f,⟨Finset.mem_map.mpr ⟨c,hc.1,rfl⟩,(hnear x c hx (h.2.1 hc.1)).mpr hc.2⟩,?_⟩
    intro D hD
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hD.1
    have H:=huniq d ⟨hd,(hnear x d hx (h.2.1 hd)).mp hD.2⟩
    exact congrArg (Finset.map f) H

/-- A genuinely nontrivial perfect odd-radius code in any finite universe
produces a nontrivial balanced beta design, using Option to add a fresh point. -/
theorem perfect_odd_implies_beta {W : Finset α} {m R : ℕ} {P : Family α}
    (hR:0<R) (h:PerfectOdd W m R P) (hn:2≤P.card) :
    ∃ (U : Finset (Option α)) (C : Family (Option α)),
      Beta U (m+1) R C ∧ Nontrivial C := by
  let f : α↪Option α := Function.Embedding.some
  let W':=W.map f
  let P':=P.map (Finset.mapEmbedding f).toEmbedding
  have hpn : 2≤P'.card := by simpa [P'] using hn
  have hp : (none:Option α)∉W' := by simp [W',f]
  have hmap := perfectOdd_map f hR h
  have hmap' : PerfectOdd W' (m+1-1) R P' := by simpa [W',P'] using hmap
  exact ⟨insert none W',liftOdd W' none P',perfect_odd_lift_beta hR hmap' hpn hp⟩

#print axioms perfect_odd_separation
#print axioms perfect_odd_lift_beta
#print axioms perfect_odd_implies_beta
end
end BalancedBeta
