module

public import problems.balanced_beta_designs.lean.LiftOdd

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]
open scoped Classical
noncomputable section

/-- The actual closed ball in the odd graph, for an arbitrary integral radius. -/
def NearOddRadius (W : Finset α) (m e : ℕ) (x y : Finset α) : Prop :=
  ∃ n≤e, Walk W m n x y

def PerfectOddRadius (W : Finset α) (m e : ℕ) (P : Family α) : Prop :=
  W.card=2*m+1 ∧ P⊆verts W m ∧
  ∀ X∈verts W m, ∃! c,c∈P ∧ NearOddRadius W m e X c

omit [DecidableEq α] in
theorem perfect_oddRadius_odd_iff {W : Finset α} {m R : ℕ} {P : Family α} :
    PerfectOddRadius W m (2*R-1) P ↔ PerfectOdd W m R P := Iff.rfl

/-- Even-radius graph nearness has exactly the asymmetric intersection formula. -/
theorem near_even_iff {W : Finset α} {m r : ℕ} (hW : W.card=2*m+1)
    {x y : Finset α} (hx:x∈verts W m) (hy:y∈verts W m) :
    NearOddRadius W m (2*r) x y ↔ dist x y≤r ∨ (x∩y).card<r := by
  constructor
  · rintro ⟨n,hn,hw⟩
    by_cases he:n%2=0
    · have hlen : n=2*(n/2) := by omega
      rw [hlen] at hw
      have H:=(walk_even hW (n/2) hx hy).mp hw
      exact Or.inl (by omega)
    · have hlen : n=2*(n/2)+1 := by omega
      rw [hlen] at hw
      have H:=(walk_odd hW (n/2) hx hy).mp hw
      exact Or.inr (by omega)
  · rintro (he|ho)
    · exact ⟨2*r,le_rfl,(walk_even hW r hx hy).mpr he⟩
    · exact ⟨2*(r-1)+1,by omega,(walk_odd hW (r-1) hx hy).mpr (by omega)⟩

private theorem near_even_symm {W : Finset α} {m r : ℕ} (hW:W.card=2*m+1)
    {x y : Finset α} (hx:x∈verts W m) (hy:y∈verts W m) :
    NearOddRadius W m (2*r) x y ↔ NearOddRadius W m (2*r) y x := by
  rw [near_even_iff hW hx hy,near_even_iff hW hy hx,
    dist_symm ((mem_verts.mp hx).2.trans (mem_verts.mp hy).2.symm),Finset.inter_comm x y]

private theorem perfect_even_no_short_walk {W : Finset α} {m r : ℕ} {P : Family α}
    (h:PerfectOddRadius W m (2*r) P) {x y : Finset α}
    (hx:x∈P) (hy:y∈P) (hne:x≠y) {n t : ℕ} (hn:n≤2*r) (ht:t≤2*r) :
    ¬Walk W m (n+t) x y := by
  intro H
  obtain ⟨z,hz,hfirst,hlast⟩:=walk_split (h.2.1 hx) H
  have hzx : NearOddRadius W m (2*r) z x :=
    (near_even_symm h.1 (h.2.1 hx) hz).mp ⟨n,hn,hfirst⟩
  have hzy : NearOddRadius W m (2*r) z y := ⟨t,ht,hlast⟩
  obtain ⟨c,hc,hu⟩:=h.2.2 z hz
  exact hne ((hu x ⟨hx,hzx⟩).trans (hu y ⟨hy,hzy⟩).symm)

/-- The separation needed by the even antipodal lift follows from literal
walks and uniqueness, not from an assumed Johnson distance condition. -/
theorem perfect_even_separation {W : Finset α} {m r : ℕ} {P : Family α}
    (hr:0<r) (h:PerfectOddRadius W m (2*r) P) {x y:Finset α}
    (hx:x∈P) (hy:y∈P) (hne:x≠y) :
    2*r+1≤dist x y ∧ 2*r≤(x∩y).card := by
  constructor
  · by_contra! hsmall
    have H:=(walk_even h.1 (2*r) (h.2.1 hx) (h.2.1 hy)).mpr (by omega : dist x y≤2*r)
    rw [show 2*(2*r)=2*r+2*r by omega] at H
    exact perfect_even_no_short_walk h hx hy hne le_rfl le_rfl H
  · by_contra! hsmall
    have H:=(walk_odd h.1 (2*r-1) (h.2.1 hx) (h.2.1 hy)).mpr (by omega : (x∩y).card≤2*r-1)
    rw [show 2*(2*r-1)+1=2*r+(2*r-1) by omega] at H
    exact perfect_even_no_short_walk h hx hy hne le_rfl (by omega) H

private theorem even_family_pair {P:Family α} (hn:2≤P.card) : ∃ x∈P,∃ y∈P,x≠y := by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<P.card)
  have he : 0<(P.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y,hy⟩:=Finset.card_pos.mp he
  exact ⟨x,hx,y,(Finset.mem_erase.mp hy).2,(Finset.mem_erase.mp hy).1.symm⟩

theorem perfect_even_parameter {W:Finset α} {k r:ℕ} {P:Family α}
    (hr:0<r) (h:PerfectOddRadius W (k-1) (2*r) P) (hn:2≤P.card) : 4*r+2≤k := by
  obtain ⟨x,hx,y,hy,hne⟩:=even_family_pair hn
  obtain ⟨h1,h2⟩:=perfect_even_separation hr h hx hy hne
  have H:=dist_inter x y
  rw [(mem_verts.mp (h.2.1 hx)).2] at H
  omega

/-- Ordinary Johnson-space perfect codes, with the actual half Hamming distance. -/
def PerfectJohnson (U : Finset α) (k r : ℕ) (C : Family α) : Prop :=
  C⊆verts U k ∧ ∀ X∈verts U k, ∃! c,c∈C ∧ dist X c≤r

private theorem generic_lift_plus {W : Finset α} {k : ℕ} {p : α}
    (hk:0<k) (hp:p∉W) {c:Finset α} (hc:c∈verts W (k-1)) :
    insert p c∈verts (insert p W) k := by
  obtain ⟨hsub,hc⟩:=mem_verts.mp hc
  exact mem_verts.mpr ⟨by intro a ha; rcases Finset.mem_insert.mp ha with rfl|ha; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (hsub ha),
    by rw [Finset.card_insert_of_notMem (fun h=>hp (hsub h)),hc]; omega⟩

private theorem generic_lift_ground {W:Finset α} {k:ℕ} {p:α}
    (hk:0<k) (hW:W.card=2*(k-1)+1) (hp:p∉W) : (insert p W).card=2*k := by
  rw [Finset.card_insert_of_notMem hp,hW]; omega

private theorem even_plus_dist {p:α} {x y:Finset α} (hp:p∉x) :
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
    exact ⟨Or.inr ha,by rintro (he|hy); exact hp (he ▸ ha); exact hny hy⟩

private theorem even_cross_dist {W x y:Finset α} {p:α} (hx:x⊆W) (hp:p∉x) :
    dist (insert p x) ((insert p W)\insert p y)=(x∩y).card+1 := by
  have H : (insert p x)\((insert p W)\insert p y)=insert p (x∩y) := by
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_inter]
    constructor
    · rintro ⟨(rfl|ha),hne⟩
      · exact Or.inl rfl
      · by_cases he:a=p
        · exact Or.inl he
        · exact Or.inr ⟨ha,by by_contra hy; exact hne ⟨Or.inr (hx ha),by tauto⟩⟩
    · rintro (rfl|⟨ha,hy⟩)
      · exact ⟨Or.inl rfl,by tauto⟩
      · exact ⟨Or.inr ha,by tauto⟩
  rw [dist,H,Finset.card_insert_of_notMem (fun h=>hp (Finset.mem_inter.mp h).1)]

private theorem generic_lift_subset {W:Finset α} {k:ℕ} {p:α} {P:Family α}
    (hk:0<k) (hW:W.card=2*(k-1)+1) (hP:P⊆verts W (k-1)) (hp:p∉W) :
    liftOdd W p P⊆verts (insert p W) k := by
  intro B hB
  obtain ⟨c,hc,he|he⟩:=mem_liftOdd.mp hB
  · rw [he]; exact generic_lift_plus hk hp (hP hc)
  · rw [he]; exact complement_vertex (generic_lift_ground hk hW hp) (generic_lift_plus hk hp (hP hc))

private theorem generic_lift_complement {W:Finset α} {k:ℕ} {p:α} {P:Family α}
    (hk:0<k) (hP:P⊆verts W (k-1)) (hp:p∉W) : ComplementClosed (insert p W) (liftOdd W p P) := by
  intro B hB
  obtain ⟨c,hc,he|he⟩:=mem_liftOdd.mp hB
  · rw [he]; exact mem_liftOdd.mpr ⟨c,hc,Or.inr rfl⟩
  · rw [he,complement_invol (mem_verts.mp (generic_lift_plus hk hp (hP hc))).1]
    exact mem_liftOdd.mpr ⟨c,hc,Or.inl rfl⟩

private theorem generic_lift_card {W:Finset α} {k:ℕ} {p:α} {P:Family α}
    (hk:0<k) (hP:P⊆verts W (k-1)) (hp:p∉W) : (liftOdd W p P).card=2*P.card := by
  have hp0 (c : Finset α) (hc:c∈P) : p∉c := fun hmem=>hp ((mem_verts.mp (hP hc)).1 hmem)
  have hi : Set.InjOn (fun c : Finset α=>insert p c) P := by
    intro x hx y hy he
    simpa [hp0 x hx,hp0 y hy] using congrArg (fun c:Finset α=>c.erase p) he
  have hci : Set.InjOn (fun c : Finset α=>(insert p W)\insert p c) P := by
    intro x hx y hy he
    apply hi hx hy
    have H := congrArg (fun c:Finset α=>(insert p W)\c) he
    rw [complement_invol (mem_verts.mp (generic_lift_plus hk hp (hP hx))).1,
      complement_invol (mem_verts.mp (generic_lift_plus hk hp (hP hy))).1] at H
    exact H
  have hd : Disjoint (P.image (fun c=>insert p c)) (P.image (fun c=>(insert p W)\insert p c)) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h1
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp h2
    have H:p∈(insert p W)\insert p y := he.symm ▸ Finset.mem_insert_self p x
    exact (Finset.mem_sdiff.mp H).2 (Finset.mem_insert_self _ _)
  rw [liftOdd,Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hi,Finset.card_image_of_injOn hci]
  omega

private theorem lift_even_separation {W:Finset α} {k r:ℕ} {p:α} {P:Family α}
    (hr:0<r) (h:PerfectOddRadius W (k-1) (2*r) P) (hn:2≤P.card) (hp:p∉W) :
    ∀ B∈liftOdd W p P,∀ D∈liftOdd W p P,B≠D→2*r+1≤dist B D := by
  have hkbig:=perfect_even_parameter hr h hn
  have hk : 0<k:=by omega
  intro B hB D hD hne
  obtain ⟨x,hx,hxrep⟩:=mem_liftOdd.mp hB
  obtain ⟨y,hy,hyrep⟩:=mem_liftOdd.mp hD
  have hxv:=generic_lift_plus hk hp (h.2.1 hx)
  have hyv:=generic_lift_plus hk hp (h.2.1 hy)
  have hxu:=(mem_verts.mp (h.2.1 hx)).1
  have hyu:=(mem_verts.mp (h.2.1 hy)).1
  have hxp : p∉x:=fun hmem=>hp (hxu hmem)
  have hyp : p∉y:=fun hmem=>hp (hyu hmem)
  have hcross : 2*r+1≤dist (insert p x) ((insert p W)\insert p y) := by
    rw [even_cross_dist hxu hxp]
    by_cases hxy:x=y
    · rw [hxy,Finset.inter_self,(mem_verts.mp (h.2.1 hy)).2]; omega
    · have H:=(perfect_even_separation hr h hx hy hxy).2
      omega
  rcases hxrep with e1|e1 <;> rcases hyrep with e2|e2
  · have hxy:x≠y:=fun he=>hne (e1.trans (he ▸ e2.symm))
    rw [e1,e2,even_plus_dist hxp]
    exact (perfect_even_separation hr h hx hy hxy).1
  · rw [e1,e2]; exact hcross
  · have hC:=generic_lift_subset hk h.1 h.2.1 hp
    rw [dist_symm ((mem_verts.mp (hC hB)).2.trans (mem_verts.mp (hC hD)).2.symm),e1,e2]
    rw [even_cross_dist hyu hyp,Finset.inter_comm y x]
    rw [even_cross_dist hxu hxp] at hcross
    exact hcross
  · have hxy:y≠x:=fun he=>hne (e1.trans (he.symm ▸ e2.symm))
    rw [e1,e2,complement_dist (mem_verts.mp hxv).1 (mem_verts.mp hyv).1,even_plus_dist hyp]
    exact (perfect_even_separation hr h hy hx hxy).1

/-- The even-radius lift is an actual ordinary perfect Johnson code. -/
theorem perfect_even_lift_Johnson {W:Finset α} {k r:ℕ} {P:Family α} {p:α}
    (hr:0<r) (h:PerfectOddRadius W (k-1) (2*r) P) (hn:2≤P.card) (hp:p∉W) :
    PerfectJohnson (insert p W) k r (liftOdd W p P) ∧
      (insert p W).card=2*k ∧ 4≤(liftOdd W p P).card ∧ 4*r+2≤k := by
  let U:=insert p W
  let C:=liftOdd W p P
  have hkbig:=perfect_even_parameter hr h hn
  have hk:0<k:=by omega
  have hU:U.card=2*k:=generic_lift_ground hk h.1 hp
  have hC:C⊆verts U k:=generic_lift_subset hk h.1 h.2.1 hp
  have hcc:ComplementClosed U C:=generic_lift_complement hk h.2.1 hp
  have hsep:∀ B∈C,∀ D∈C,B≠D→2*r+1≤dist B D:=lift_even_separation hr h hn hp
  have hcard:C.card=2*P.card:=generic_lift_card hk h.2.1 hp
  have hplus (X:Finset α) (hX:X∈verts U k) (hpX:p∈X) : ∃ B∈C,dist X B≤r := by
    let x:=X.erase p
    have hx:x∈verts W (k-1):=by
      refine mem_verts.mpr ⟨?_,?_⟩
      · intro a ha
        obtain ⟨hnp,haX⟩:=Finset.mem_erase.mp ha
        have haU: a∈U:=(mem_verts.mp hX).1 haX
        exact (Finset.mem_insert.mp haU).resolve_left hnp
      · rw [Finset.card_erase_of_mem hpX,(mem_verts.mp hX).2]
    obtain ⟨c,hc,hu⟩:=h.2.2 x hx
    have hcW:=(mem_verts.mp (h.2.1 hc.1)).1
    have hxp:p∉x:=Finset.notMem_erase p X
    have he:insert p x=X:=Finset.insert_erase hpX
    rcases (near_even_iff h.1 hx (h.2.1 hc.1)).mp hc.2 with hh|hh
    · refine ⟨insert p c,mem_liftOdd.mpr ⟨c,hc.1,Or.inl rfl⟩,?_⟩
      rw [←he,even_plus_dist hxp]; exact hh
    · refine ⟨U\insert p c,mem_liftOdd.mpr ⟨c,hc.1,Or.inr rfl⟩,?_⟩
      rw [←he,even_cross_dist (mem_verts.mp hx).1 hxp]; omega
  have hex (X:Finset α) (hX:X∈verts U k) : ∃ B∈C,dist X B≤r := by
    by_cases hpX:p∈X
    · exact hplus X hX hpX
    · have hXp:=complement_vertex hU hX
      obtain ⟨B,hB,hd⟩:=hplus (U\X) hXp (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,hpX⟩)
      refine ⟨U\B,hcc B hB,?_⟩
      have hBv:=hC hB
      have hb':=complement_vertex hU hBv
      calc
        dist X (U\B)=dist (U\(U\X)) (U\B) := by rw [complement_invol (mem_verts.mp hX).1]
        _ = dist B (U\X) := complement_dist (mem_verts.mp hXp).1 (mem_verts.mp hBv).1
        _ = dist (U\X) B := dist_symm ((mem_verts.mp hBv).2.trans (mem_verts.mp hXp).2.symm)
        _ ≤ r := hd
  have HC : 4≤(liftOdd W p P).card := by
    change 4≤C.card
    omega
  refine ⟨⟨hC,?_⟩,hU,HC,hkbig⟩
  intro X hX
  obtain ⟨B,hB,hd⟩:=hex X hX
  refine ⟨B,⟨hB,hd⟩,?_⟩
  intro D hD
  by_contra hne
  have H:=hsep D hD.1 B hB hne
  have he:=dist_triangle D X B
  rw [dist_symm ((mem_verts.mp (hC hD.1)).2.trans (mem_verts.mp hX).2.symm)] at he
  have H2:=hD.2
  omega

/-- The exact general-radius perfect-code condition is invariant under a
finite-set embedding. -/
theorem perfect_radius_map {β:Type*} [DecidableEq β] (f:α↪β)
    {W:Finset α} {m e:ℕ} {P:Family α} (h:PerfectOddRadius W m e P) :
    PerfectOddRadius (W.map f) m e (P.map (Finset.mapEmbedding f).toEmbedding) := by
  let emb:=(Finset.mapEmbedding f).toEmbedding
  have hverts:verts (W.map f) m=(verts W m).map emb:=Finset.powersetCard_map f m W
  have hW:(W.map f).card=2*m+1:=by rw [Finset.card_map,h.1]
  have hmap (x:Finset α) (hx:x∈verts W m):x.map f∈verts (W.map f) m:=by rw [hverts]; exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  have hwalk (n:ℕ) (x y:Finset α) (hx:x∈verts W m) (hy:y∈verts W m) :
      Walk (W.map f) m n (x.map f) (y.map f) ↔ Walk W m n x y := by
    by_cases he:n%2=0
    · rw [show n=2*(n/2) by omega,walk_even hW _ (hmap x hx) (hmap y hy),walk_even h.1 _ hx hy]
      simp [dist,←Finset.map_sdiff]
    · rw [show n=2*(n/2)+1 by omega,walk_odd hW _ (hmap x hx) (hmap y hy),walk_odd h.1 _ hx hy]
      simp [←Finset.map_inter]
  have hnear (x y:Finset α) (hx:x∈verts W m) (hy:y∈verts W m) :
      NearOddRadius (W.map f) m e (x.map f) (y.map f) ↔ NearOddRadius W m e x y := by
    constructor <;> rintro ⟨n,hn,hw⟩
    · exact ⟨n,hn,(hwalk n x y hx hy).mp hw⟩
    · exact ⟨n,hn,(hwalk n x y hx hy).mpr hw⟩
  refine ⟨hW,?_,?_⟩
  · rw [hverts]; exact Finset.map_subset_map.mpr h.2.1
  · intro X hX
    rw [hverts] at hX
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hX
    obtain ⟨c,hc,huniq⟩:=h.2.2 x hx
    refine ⟨c.map f,⟨Finset.mem_map.mpr ⟨c,hc.1,rfl⟩,(hnear x c hx (h.2.1 hc.1)).mpr hc.2⟩,?_⟩
    intro D hD
    obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp hD.1
    exact congrArg (Finset.map f) (huniq d ⟨hd,(hnear x d hx (h.2.1 hd)).mp hD.2⟩)

/-- Add a fresh point even when the original ambient type is exhausted. -/
theorem perfect_even_implies_johnson {W:Finset α} {m r:ℕ} {P:Family α}
    (hr:0<r) (h:PerfectOddRadius W m (2*r) P) (hn:2≤P.card) :
    ∃ (U:Finset (Option α)) (C:Family (Option α)),
      PerfectJohnson U (m+1) r C ∧ U.card=2*(m+1) ∧ 4≤C.card ∧ 4*r+2≤m+1 := by
  let f:α↪Option α:=Function.Embedding.some
  let W':=W.map f
  let P':=P.map (Finset.mapEmbedding f).toEmbedding
  have hp : (none:Option α)∉W':=by simp [W',f]
  have hpn : 2≤P'.card:=by simpa [P'] using hn
  have hmap : PerfectOddRadius W' (m+1-1) (2*r) P' := by simpa [W',P'] using perfect_radius_map f h
  exact ⟨insert none W',liftOdd W' none P',perfect_even_lift_Johnson hr hmap hpn hp⟩

universe u
/-- Published theorem, not a Lean axiom: Etzion–Zhang–Zhong, arXiv:2609.23128v5,
§1, Theorem 1.1. The source defines nontrivial radii 1≤e<w and excludes
w=2e+1 in the balanced n=2w case. We use its ordinary Johnson-ball statement
in the range n≥2w (the complementary range is equivalent). -/
def EZJohnsonNoNontrivial : Prop :=
  ∀ (β:Type u) [DecidableEq β] (U:Finset β) (w e:ℕ) (C:Family β),
    2*w≤U.card → 0<e → e<w → (U.card=2*w→w≠2*e+1) → ¬PerfectJohnson U w e C

/-- The newly proved balanced beta exclusion is the other input to Godsil's
full odd-graph radius question. This is a conversion theorem, not an axiom. -/
def BalancedBetaExclusion : Prop :=
  ∀ (β:Type u) [DecidableEq β] (U:Finset β) (k R:ℕ) (C:Family β),
    1<R → Beta U k R C → Nontrivial C → False

/-- Complete radius conversion for the 1995 odd-graph question. The even
part explicitly uses the already known Johnson theorem, while the odd
part uses the balanced beta theorem. -/
theorem godsil_of_beta_and_EZ {β:Type u} [DecidableEq β]
    (hJ:EZJohnsonNoNontrivial.{u}) (hB:BalancedBetaExclusion.{u})
    {W:Finset β} {m e:ℕ} {P:Family β} (he:2≤e) (hn:2≤P.card) :
    ¬PerfectOddRadius W m e P := by
  intro h
  by_cases hev:e%2=0
  · let r:=e/2
    have hr:0<r:=by dsimp [r]; omega
    have heq:e=2*r:=by dsimp [r]; omega
    rw [heq] at h
    obtain ⟨U,C,hC,hU,hcard,hk⟩:=perfect_even_implies_johnson hr h hn
    exact hJ (Option β) U (m+1) r C (by omega) hr (by omega) (by intro _; omega) hC
  · let R:=e/2+1
    have hR:1<R:=by dsimp [R]; omega
    have heq:e=2*R-1:=by dsimp [R]; omega
    rw [heq] at h
    obtain ⟨U,C,hC,hnC⟩:=perfect_odd_implies_beta (by omega) ((perfect_oddRadius_odd_iff).mp h) hn
    exact hB (Option β) U (m+1) R C hR hC hnC

#print axioms perfect_even_lift_Johnson
#print axioms perfect_even_implies_johnson
#print axioms godsil_of_beta_and_EZ
end
end BalancedBeta
