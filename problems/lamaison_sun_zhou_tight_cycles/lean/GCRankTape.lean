module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCGeometry
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCReach
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset
/-- Rank order is represented by distinct integer ranks from 1 to n. -/
def RankOrder (n : ℕ) (P : ℕ→ℕ) : Prop :=
    (∀ i : Fin n, 1≤P i.val ∧ P i.val≤n) ∧
    Function.Injective (fun i : Fin n => P i.val)

/-- Zero-based rank of a deleted vertex in the given edge. -/
def rankCount {n : ℕ} (P : ℕ→ℕ) (e : Finset (Fin n)) (v : Fin n) : ℕ :=
    (e.filter (fun u => P u.val<P v.val)).card

theorem rankCount_lt {n k : ℕ} (hn : k+2≤n) (P : ℕ→ℕ) (i v : Fin n)
    (hv : v∈edge k i) : rankCount P (edge k i) v < k := by
  have hcard := edge_card (by omega : k≤n) i
  suffices rankCount P (edge k i) v < (edge k i).card by omega
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _,?_⟩
  intro he
  have H : v∈(edge k i).filter (fun u=>P u.val<P v.val) := he.symm ▸ hv
  exact (Nat.lt_irrefl _) (mem_filter.mp H).2

def rankIdx {n k : ℕ} (hn : k+2≤n) (P : ℕ→ℕ) (i v : Fin n) (hv : v∈edge k i) : Fin (k) :=
  ⟨rankCount P (edge k i) v,rankCount_lt hn P i v hv⟩

/-- A single consistent coloring of actual shadow faces, with all ordered edge
tuples admissible. The rank order is an explicit total order on vertices. -/
def Admits {C : Type*} (n k : ℕ) (_hk : 3 ≤ k) (hn : k+2≤n) (T : Finset (Fin (k)→C)) : Prop :=
  ∃ (P : ℕ→ℕ), RankOrder n P ∧ ∃ (φ : Finset (Fin n)→C)
    (t : Fin n → Fin (k)→C),
    (∀ i, t i∈T) ∧ ∀ i v (hv : v∈edge k i), φ (shadow k i v)=t i (rankIdx hn P i v hv)

/-- Consistent tuples on consecutive edges induce an actual palette coloring. -/
theorem admits_of_consecutive {C : Type*} (n k : ℕ) (hk : 3 ≤ k) (hn : k+2≤n) (T : Finset (Fin (k)→C))
    (P : ℕ→ℕ) (hP : RankOrder n P) (t : Fin n→Fin (k)→C) (ht : ∀ i,t i∈T)
    (hcon : ∀ i, t i (rankIdx hn P i i (current_mem hk hn i)) =
                 t (next i) (rankIdx hn P (next i) (incoming k i) (incoming_mem hk hn i))) :
    Admits n k hk hn T := by
  classical
  have hcompat (i j v w : Fin n) (hv : v∈edge k i) (hw : w∈edge k j)
      (he : shadow k i v=shadow k j w) : t i (rankIdx hn P i v hv)=t j (rankIdx hn P j w hw) := by
    rcases shadow_collision hk hn hv hw he with ⟨hij,hvw⟩|⟨hij,hvi,hwj⟩|⟨hij,hwj,hvi⟩
    · subst j; subst w; rfl
    · subst j; subst v; subst w; exact hcon i
    · subst i; subst w; subst v; exact (hcon j).symm
  let valid (S : Finset (Fin n)) (c : C) : Prop :=
    ∃ (i v : Fin n) (hv : v∈edge k i), S=shadow k i v ∧ c=t i (rankIdx hn P i v hv)
  let defaultColor : C := t ⟨0,by omega⟩ ⟨0,by omega⟩
  let φ (S : Finset (Fin n)) : C := if h : ∃ c, valid S c then Classical.choose h else defaultColor
  refine ⟨P,hP,φ,t,ht,?_⟩
  intro i v hv
  have hex : ∃ c, valid (shadow k i v) c := ⟨_,i,v,hv,rfl,rfl⟩
  have H : valid (shadow k i v) (φ (shadow k i v)) := by
    simp only [φ,dite_eq_left hex]
    exact Classical.choose_spec hex
  obtain ⟨j,w,hw,he,hc⟩ := H
  exact hc.trans (hcompat i j v w hv hw he).symm


def coord (k : ℕ) (hk : 3 ≤ k) (a : ℕ) : Fin (k) :=
  ⟨(a-1) % k, Nat.mod_lt _ (by omega)⟩

def ocoord (k : ℕ) (hk : 3 ≤ k) (rev : Bool) (a : ℕ) : Fin (k) :=
  coord k hk (if rev then k+1-a else a)

theorem coord_val (k : ℕ) (hk : 3 ≤ k) {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ k) :
    (coord k hk a).val = a-1 := by
  change (a-1)%k=a-1
  exact Nat.mod_eq_of_lt (by omega)

theorem ocoord_inj (k : ℕ) (hk : 3 ≤ k) (rev : Bool) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ k) (hb : 1 ≤ b) (hb' : b ≤ k)
    (he : ocoord k hk rev a=ocoord k hk rev b) : a=b := by
  have h := congrArg Fin.val he
  cases rev <;> simp only [ocoord, Bool.false_eq_true, ite_false, ite_true] at h
  · rw [coord_val k hk ha ha', coord_val k hk hb hb'] at h; omega
  · rw [coord_val k hk (by omega : 1 ≤ k+1-a) (by omega),coord_val k hk (by omega : 1 ≤ k+1-b) (by omega)] at h; omega

theorem ocoord_surj (k : ℕ) (hk : 3 ≤ k) (rev : Bool) (j : Fin (k)) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ ocoord k hk rev a=j := by
  have hj := j.isLt
  cases rev
  · refine ⟨j.val+1,by omega,by omega,?_⟩
    apply Fin.ext
    simp only [ocoord,Bool.false_eq_true,ite_false]
    rw [coord_val k hk (by omega) (by omega)]
    omega
  · refine ⟨k-j.val,by omega,by omega,?_⟩
    apply Fin.ext
    simp only [ocoord,ite_true]
    rw [coord_val k hk (by omega) (by omega)]
    omega


/-- On each cycle edge, deleted-vertex ranks are injective (strict order by P). -/
theorem rankIdx_injective {n k : ℕ} (hn : k+2≤n) {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) :
    Function.Injective (fun v : {v : Fin n // v∈edge k i} => rankIdx hn P i v.val v.property) := by
  intro u v he
  by_contra hne
  have hv : u.val≠v.val := fun h=>hne (Subtype.ext h)
  have hPne : P u.val.val ≠ P v.val.val := fun h=>hv (hP.2 h)
  have hc := congrArg Fin.val he
  change rankCount P (edge k i) u.val = rankCount P (edge k i) v.val at hc
  have hlt (a b : {v : Fin n // v∈edge k i}) (hab : P a.val.val<P b.val.val) :
      rankCount P (edge k i) a.val < rankCount P (edge k i) b.val := by
    unfold rankCount
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hx,hh⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,lt_trans hh hab⟩
    · intro h
      have H : a.val∈(edge k i).filter (fun x=>P x.val<P b.val.val) := mem_filter.mpr ⟨a.property,hab⟩
      rw [←h] at H
      exact (Nat.lt_irrefl _) (mem_filter.mp H).2
  rcases Nat.lt_or_gt_of_ne hPne with h|h
  · have := hlt u v h; omega
  · have := hlt v u h; omega

/-- Deleted-vertex ranks exhaust all k coordinates of the edge. -/
theorem rankIdx_bijective {n k : ℕ} (hn : k+2≤n) {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) :
    Function.Bijective (fun v : {v : Fin n // v∈edge k i} => rankIdx hn P i v.val v.property) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨rankIdx_injective hn hP i,?_⟩
  rw [Fintype.card_coe,edge_card (by omega : k≤n) i,Fintype.card_fin]

/-- Reverse every total order rank. -/
def reverseRank (n : ℕ) (P : ℕ→ℕ) : ℕ→ℕ := fun i=>n+1-P i

theorem reverseRank_order {n : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P) : RankOrder n (reverseRank n P) := by
  constructor
  · intro i; have := hP.1 i; unfold reverseRank; omega
  · intro i j h; have hi := hP.1 i; have hj := hP.1 j
    apply hP.2
    change n+1-P i.val=n+1-P j.val at h
    change P i.val=P j.val
    omega

/-- Reversal of total order reflects the zero-based coordinate of any deleted vertex. -/
theorem rankCount_reverse {n k : ℕ} (hn : k+2≤n) {P : ℕ→ℕ} (hP : RankOrder n P)
    (i v : Fin n) (hv : v∈edge k i) :
    rankCount (reverseRank n P) (edge k i) v + rankCount P (edge k i) v + 1 = k := by
  let E := edge k i
  let S := E.filter (fun u=>P u.val<P v.val)
  have hle : S⊆E.erase v := by
    intro x hx
    obtain ⟨hx,hxx⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,hx⟩
    intro h; subst x; exact (Nat.lt_irrefl _) hxx
  have he : E.filter (fun u=>reverseRank n P u.val<reverseRank n P v.val) = (E.erase v)\S := by
    apply Finset.ext
    intro x
    have hx := hP.1 x; have hv' := hP.1 v
    constructor
    · intro h
      obtain ⟨hxE,hh⟩ := Finset.mem_filter.mp h
      change n+1-P x.val < n+1-P v.val at hh
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_,hxE⟩,?_⟩
      · intro hxv; subst x; omega
      · intro hs
        have hxx := (Finset.mem_filter.mp hs).2
        omega
    · intro h
      obtain ⟨he,hnot⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hxv,hxE⟩ := Finset.mem_erase.mp he
      have hn : P x.val ≠ P v.val := fun h=>hxv (hP.2 h)
      have hnl : ¬ P x.val<P v.val := fun h=>hnot (Finset.mem_filter.mpr ⟨hxE,h⟩)
      refine Finset.mem_filter.mpr ⟨hxE,?_⟩
      change n+1-P x.val < n+1-P v.val
      omega
  have hc := card_sdiff_add_card_eq_card hle
  have hd : (E.erase v).card+1=k := by
    have hp : 0 < (edge k i).card := card_pos.mpr ⟨v,hv⟩
    rw [edge_card (by omega : k≤n) i] at hp
    rw [card_erase_of_mem hv]
    rw [edge_card (by omega : k≤n) i]
    omega
  unfold rankCount
  change (E.filter _).card + S.card + 1 = k
  rw [he]
  omega


def diagPair (a : ℕ) : ℕ×ℕ := (a,a)

def JoinOn {C : Type*} (k : ℕ) (hk : 3 ≤ k) (rev : Bool)
    (T K : Finset (Fin (k)→C)) (W : List ℕ) : Prop :=
    ∀ u∈K,∀ v∈K, LSZTightCycles.ShortCycle.Reach T (W.map (ocoord k hk rev)) u v

/-- Reachability along possibly unequal coordinates, keeping all intermediate tuples in T. -/
def MixedReach {C : Type*} (k : ℕ) (hk : 3 ≤ k) (rev : Bool)
    (T : Finset (Fin (k)→C)) : List (ℕ×ℕ) → (Fin (k)→C) → (Fin (k)→C) → Prop :=
  List.rec (motive := fun _ => (Fin (k)→C) → (Fin (k)→C) → Prop)
    (fun u v => u=v)
    (fun ab _ ih u v => ∃ z∈T, u (ocoord k hk rev ab.1)=z (ocoord k hk rev ab.2) ∧ ih z v)

variable {k : ℕ} {hk : 3 ≤ k} {rev : Bool} {C : Type*}
variable {T K : Finset (Fin (k)→C)}
variable {u v z : Fin (k)→C}

theorem mixed_single {a b : ℕ} (hv : v∈T) (h : u (ocoord k hk rev a)=v (ocoord k hk rev b)) :
    MixedReach k hk rev T [(a,b)] u v := ⟨v,hv,h,rfl⟩

theorem mixed_append {l r : List (ℕ×ℕ)} :
    MixedReach k hk rev T (l++r) u v ↔ ∃ z, MixedReach k hk rev T l u z ∧ MixedReach k hk rev T r z v := by
  induction l generalizing u with
  | nil => simp [MixedReach]
  | cons x l ih =>
    rcases x with ⟨a,b⟩
    simp only [List.cons_append,MixedReach]
    constructor
    · rintro ⟨t,ht,hu,h⟩
      obtain ⟨z,h₁,h₂⟩ := ih.mp h
      exact ⟨z,⟨t,ht,hu,h₁⟩,h₂⟩
    · rintro ⟨z,⟨t,ht,hu,h₁⟩,h₂⟩
      exact ⟨t,ht,hu,ih.mpr ⟨z,h₁,h₂⟩⟩

theorem mixed_join {l r : List (ℕ×ℕ)} (h₁ : MixedReach k hk rev T l u z)
    (h₂ : MixedReach k hk rev T r z v) : MixedReach k hk rev T (l++r) u v := mixed_append.mpr ⟨z,h₁,h₂⟩

theorem mixed_diag {W : List ℕ} :
    MixedReach k hk rev T (W.map diagPair) u v ↔ LSZTightCycles.ShortCycle.Reach T (W.map (ocoord k hk rev)) u v := by
  induction W generalizing u with
  | nil => rfl
  | cons a W ih =>
    change (∃ z∈T, u (ocoord k hk rev a)=z (ocoord k hk rev a) ∧ MixedReach k hk rev T (W.map diagPair) z v) ↔
      (∃ z∈T, u (ocoord k hk rev a)=z (ocoord k hk rev a) ∧ LSZTightCycles.ShortCycle.Reach T (W.map (ocoord k hk rev)) z v)
    constructor
    · rintro ⟨z,hz,hagree,hrest⟩
      exact ⟨z,hz,hagree,ih.mp hrest⟩
    · rintro ⟨z,hz,hagree,hrest⟩
      exact ⟨z,hz,hagree,ih.mpr hrest⟩

theorem mixed_hold {W : List ℕ} (hu : u∈T) : MixedReach k hk rev T (W.map diagPair) u u :=
  mixed_diag.mpr (LSZTightCycles.ShortCycle.reach_refl hu _)

/-- Convert a path into a tuple trace indexed by the number of used entries. -/
theorem mixed_trace {W : List (ℕ×ℕ)} (hu : u∈T) (hr : MixedReach k hk rev T W u v) :
    ∃ f : ℕ→Fin (k)→C, f 0=u ∧ f W.length=v ∧ (∀ i≤W.length,f i∈T) ∧
      ∀ (i : ℕ) (hi : i<W.length), f i (ocoord k hk rev W[i].1)=f (i+1) (ocoord k hk rev W[i].2) := by
  induction W generalizing u with
  | nil =>
    have he : u=v := hr
    exact ⟨fun _=>u,rfl,he,fun _ _=>hu,fun _ hi=>False.elim (by simp at hi)⟩
  | cons a W ih =>
    rcases a with ⟨a,b⟩
    obtain ⟨z,hz,hagree,hrest⟩ := hr
    obtain ⟨g,hg0,hglen,hgmem,hgstep⟩ := ih hz hrest
    let f : ℕ→Fin (k)→C := fun i=>if i=0 then u else g (i-1)
    refine ⟨f,by simp [f],?_,?_,?_⟩
    · simp [f,hglen]
    · intro i hi
      cases i with
      | zero => simpa [f] using hu
      | succ i => exact (by simpa [f] using hgmem i (by simp at hi;omega))
    · intro i hi
      cases i with
      | zero => simpa [f,hg0] using hagree
      | succ i => simpa [f] using hgstep i (by simp at hi;omega)

theorem mixed_switch_diag {W : List ℕ} {a : ℕ} (ha : a∈W) (hu : u∈T) (hv : v∈T)
    (h : u (ocoord k hk rev a)=v (ocoord k hk rev a)) :
    MixedReach k hk rev T (W.map diagPair) u v := by
  induction W with
  | nil => simp at ha
  | cons b W ih =>
    simp only [List.mem_cons] at ha
    rcases ha with hab | ha
    · subst b
      exact ⟨v,hv,h,mixed_hold hv⟩
    · exact ⟨u,hu,rfl,ih ha⟩

/-- One-based ranks of the outgoing and incoming vertices in their respective windows. -/
def rankPair {n : ℕ} (k : ℕ) (P : ℕ→ℕ) (i : Fin n) : ℕ×ℕ :=
  (rankCount P (edge k i) i+1,rankCount P (edge k (next i)) (incoming k i)+1)

def tape (n k : ℕ) (P : ℕ→ℕ) : List (ℕ×ℕ) :=
  (List.finRange n).map (rankPair k P)

def WordRealized (n k : ℕ) (W : List (ℕ×ℕ)) : Prop :=
  ∃ P : ℕ→ℕ, RankOrder n P ∧ tape n k P=W

theorem tape_length (n k : ℕ) (P : ℕ→ℕ) : (tape n k P).length=n := by simp [tape]

theorem tape_get (n k : ℕ) (P : ℕ→ℕ) (i : Fin n) :
    (tape n k P)[i.val]'(by rw [tape_length]; exact i.isLt) = rankPair k P i := by
  simp [tape]

theorem oriented_rank {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (rev : Bool)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i v : Fin n) (hv : v∈edge k i) :
    rankIdx hn (if rev then reverseRank n P else P) i v hv =
      ocoord k hk rev (rankCount P (edge k i) v+1) := by
  have hc := rankCount_lt hn P i v hv
  apply Fin.ext
  cases rev
  · simp only [ocoord, Bool.false_eq_true, ite_false, rankIdx]
    rw [coord_val k hk (by omega) (by omega)]
    omega
  · have H := rankCount_reverse hn hP i v hv
    simp only [ocoord,ite_true,rankIdx]
    rw [coord_val k hk (by omega) (by omega)]
    omega

theorem admits_of_tape (n k : ℕ) (hk : 3≤k) (hn : k+2≤n) (rev : Bool)
    (T : Finset (Fin k→C)) (P : ℕ→ℕ) (hP : RankOrder n P)
    (u : Fin k→C) (hu : u∈T)
    (hr : MixedReach k hk rev T (tape n k P) u u) : Admits n k hk hn T := by
  obtain ⟨f,hf0,hflen,hmem,hstep⟩ := mixed_trace hu hr
  have hl := tape_length n k P
  let t : Fin n→Fin k→C := fun i=>f i.val
  refine admits_of_consecutive n k hk hn T (if rev then reverseRank n P else P) ?_ t ?_ ?_
  · cases rev
    · exact hP
    · exact reverseRank_order hP
  · intro i; exact hmem _ (by have := i.isLt; omega)
  · intro i
    rw [oriented_rank hk hn rev hP,oriented_rank hk hn rev hP]
    have hi : i.val<(tape n k P).length := by rw [hl]; exact i.isLt
    have H := hstep i.val hi
    rw [tape_get] at H
    have hnext : f (i.val+1)=t (next i) := by
      by_cases hh : i.val+1=n
      · have hv : i.val+1=(tape n k P).length := by omega
        rw [hv,hflen]
        change u=f ((i.val+1)%n)
        rw [hh,Nat.mod_self,hf0]
      · have hi' := i.isLt
        change f (i.val+1)=f ((i.val+1)%n)
        rw [Nat.mod_eq_of_lt (by omega)]
    change t i (ocoord k hk rev (rankPair k P i).1) =
      t (next i) (ocoord k hk rev (rankPair k P i).2)
    rw [←hnext]
    exact H

theorem admits_of_word {n : ℕ} (hn : k+2≤n) {W : List (ℕ×ℕ)}
    (hW : WordRealized n k W) (hu : u∈T)
    (h : MixedReach k hk rev T W u u) : Admits n k hk hn T := by
  obtain ⟨P,hP,hE⟩ := hW
  apply admits_of_tape n k hk hn rev T P hP u hu
  rwa [hE]

/-- Pure natural-number formula for the rank of the vertex at offset a of a window. -/
def rankAt (n k : ℕ) (P : ℕ→ℕ) (i a : ℕ) : ℕ :=
  ((Finset.range k).filter (fun b=>P ((i+b)%n)<P ((i+a)%n))).card+1

theorem rankAt_actual {n k : ℕ} (hn : k≤n) (P : ℕ→ℕ) (i : Fin n) (a : ℕ) :
    rankAt n k P i.val a = rankCount P (edge k i) (step i a)+1 := by
  let S := (Finset.range k).filter (fun b=>P ((i.val+b)%n)<P ((i.val+a)%n))
  have he : S.image (step i) = (edge k i).filter (fun x=>P x.val<P (step i a).val) := by
    apply Finset.ext
    intro x
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨hbr,hbp⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨b,mem_range.mp hbr⟩,mem_univ _,rfl⟩,hbp⟩
    · intro h
      obtain ⟨hx,hp⟩ := mem_filter.mp h
      obtain ⟨b,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨b.val,mem_filter.mpr ⟨mem_range.mpr b.isLt,hp⟩,rfl⟩
  have hinj : Set.InjOn (step i) S := by
    intro b hb c hc h
    exact step_inj i (by have := mem_range.mp (mem_filter.mp hb).1; omega)
      (by have := mem_range.mp (mem_filter.mp hc).1; omega) h
  have h := congrArg Finset.card he
  rw [card_image_of_injOn hinj] at h
  change S.card+1=_
  unfold rankCount
  omega

theorem rankPair_eq_rankAt {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (P : ℕ→ℕ) (i : Fin n) :
    rankPair k P i =
      (rankAt n k P i.val 0,rankAt n k P ((i.val+1)%n) (k-1)) := by
  have hstep : step (next i) (k-1)=incoming k i := by
    have H : dist (next i) (incoming k i)=k-1 := by
      unfold next incoming
      rw [dist_step_step i (a:=1) (b:=k) (by omega) (by omega),ite_eq_left (by omega : 1≤k)]
    rw [←H,step_dist]
  have hnext : (next i).val=(i.val+1)%n := rfl
  rw [←hnext,rankAt_actual (by omega) P i 0,step_zero,
    rankAt_actual (by omega) P (next i) (k-1),hstep]
  rfl


end LSZTightCycles.GeneralCycle
