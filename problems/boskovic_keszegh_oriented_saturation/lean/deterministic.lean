module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! The deterministic reduction from the robust seed to maximal-free oriented graphs with a deficit. -/

@[expose] public section

namespace OriSat
abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Arcs (n : ℕ) := Finset (Arc n)
def Oriented {n : ℕ} (H : Arcs n) : Prop :=
  (∀ v, (v,v) ∉ H) ∧ (∀ u v, (u,v) ∈ H → (v,u) ∉ H)
def Embeds {h n : ℕ} (F : Arcs h) (H : Arcs n) : Prop :=
  ∃ f : Fin h ↪ Fin n, ∀ u v, (u,v) ∈ F → (f u,f v) ∈ H
def Saturated {h n : ℕ} (F : Arcs h) (H : Arcs n) : Prop :=
  Oriented H ∧ ¬Embeds F H ∧ ∀ u v, u ≠ v → (u,v) ∉ H → (v,u) ∉ H → Embeds F (insert (u,v) H)
theorem oriented_insert {n : ℕ} {H : Arcs n} (ho : Oriented H)
    {u v : Fin n} (huv : u ≠ v) (hrev : (v,u) ∉ H) : Oriented (insert (u,v) H) := by
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with hh | hh
    · exact huv <| (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
    · exact ho.1 w hh
  · intro x y hxy hyx
    rcases Finset.mem_insert.mp hxy with hxy | hxy
    · have hxu : x = u := congrArg Prod.fst hxy
      have hyv : y = v := congrArg Prod.snd hxy
      subst x; subst y
      rcases Finset.mem_insert.mp hyx with h | h
      · exact huv (congrArg Prod.snd h)
      · exact hrev h
    · rcases Finset.mem_insert.mp hyx with h | h
      · have hyu : y = u := congrArg Prod.fst h
        have hxv : x = v := congrArg Prod.snd h
        subst x; subst y
        exact hrev hxy
      · exact ho.2 x y hxy h

theorem maximal_extension {h n : ℕ} (F : Arcs h) (J : Arcs n)
    (hj : Oriented J) (hfree : ¬Embeds F J) :
    ∃ H, J ⊆ H ∧ Saturated F H := by
  classical
  let S : Finset (Arcs n) := Finset.univ.filter fun H => J ⊆ H ∧ Oriented H ∧ ¬Embeds F H
  have memS (H : Arcs n) : H ∈ S ↔ J ⊆ H ∧ Oriented H ∧ ¬Embeds F H := by simp [S]
  have hnonempty : S.Nonempty := ⟨J, (memS J).2 ⟨fun _ h => h, hj, hfree⟩⟩
  obtain ⟨H,hH,hbest⟩ := Finset.exists_max_image S Finset.card hnonempty
  have hH' := (memS H).1 hH
  refine ⟨H, hH'.1, hH'.2.1, hH'.2.2, ?_⟩
  intro u v huv huvH hvuH
  by_contra hf
  have hJ' : J ⊆ insert (u,v) H := hH'.1.trans (Finset.subset_insert _ _)
  have hc := hbest (insert (u,v) H) ((memS _).2 ⟨hJ', oriented_insert hH'.2.1 huv hvuH, hf⟩)
  simp [Finset.card_insert_of_notMem huvH] at hc

theorem deficit_of_seed {h n : ℕ} (F : Arcs h) (J : Arcs n) (M : ℕ)
    (hj : Oriented J) (hfree : ¬Embeds F J)
    (hdense : ∀ H : Arcs n, J ⊆ H → Oriented H → n.choose 2 < H.card + M → Embeds F H) :
    ∃ H : Arcs n, Saturated F H ∧ H.card + M ≤ n.choose 2 := by
  obtain ⟨H, hJ, hsat⟩ := maximal_extension F J hj hfree
  exact ⟨H, hsat, le_of_not_gt fun hgt => hsat.2.1 (hdense H hJ hsat.1 hgt)⟩

theorem low_degree_class_bound (x t : ℕ) (h : x * (x-1) ≤ 2*(x*t+t*t)) : x ≤ 4*t+1 := by
  by_contra! hbig
  have xp : x ≥ 1 := by omega
  have heq : x - 1 + 1 = x := by omega
  have hp : (x : ℤ) - 1 = ((x-1 : ℕ) : ℤ) := by omega
  have hx : (x : ℤ) ≥ 4*(t:ℤ)+2 := by omega
  have hc : (x:ℤ) * ((x:ℤ)-1) ≤ 2*((x:ℤ)*(t:ℤ)+(t:ℤ)*(t:ℤ)) := by rw [hp]; exact_mod_cast h
  have hprod := mul_nonneg (show 0 ≤ (x:ℤ)-4*(t:ℤ)-2 by omega) (show 0 ≤ (x:ℤ)+2*(t:ℤ)+1 by omega)
  nlinarith [sq_nonneg (t:ℤ), (Int.natCast_nonneg t)]
end OriSat
namespace OriSat
def missing {n : ℕ} (H : Arcs n) : Arcs n :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p ∉ H ∧ p.swap ∉ H

def incoming {n : ℕ} (H : Arcs n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter fun u => (u,v) ∈ H

def lowIn {n : ℕ} (H : Arcs n) (S : Finset (Fin n)) (t : ℕ) :=
  S.filter fun v => (incoming H S v).card < t

def reverse {n : ℕ} (H : Arcs n) : Arcs n := H.image Prod.swap
@[simp] theorem mem_reverse {n : ℕ} {u v : Fin n} {H : Arcs n} :
    (u,v) ∈ reverse H ↔ (v,u) ∈ H := by
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,hab,h⟩ := Finset.mem_image.mp hm
    have hu : b = u := congrArg Prod.fst h
    have hv : a = v := congrArg Prod.snd h
    subst b; subst a
    exact hab
  · intro hm
    exact Finset.mem_image.mpr ⟨(v,u),hm,rfl⟩

@[simp] theorem missing_reverse {n : ℕ} (H : Arcs n) : missing (reverse H) = missing H := by
  ext ⟨u,v⟩
  simp [missing, and_comm]

theorem lowIn_bound {n : ℕ} (H : Arcs n) (S : Finset (Fin n)) (t : ℕ)
    (hmiss : (missing H).card ≤ 2*t*t) : (lowIn H S t).card ≤ 4*t+1 := by
  classical
  let X := lowIn H S t
  let D := X.image fun v => (v,v)
  let A (v : Fin n) := (incoming H S v).image fun u => (u,v)
  let R := X.biUnion A
  have hX (v : Fin n) (hv : v ∈ X) : v ∈ S ∧ (incoming H S v).card < t :=
    Finset.mem_filter.mp hv
  have hR : R.card ≤ X.card*t := calc
    R.card ≤ ∑ v ∈ X, (A v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ X, t := Finset.sum_le_sum fun v hv =>
      le_trans Finset.card_image_le (Nat.le_of_lt (hX v hv).2)
    _ = X.card*t := by simp
  have hcover : X.product X ⊆ D ∪ R ∪ R.image Prod.swap ∪ missing H := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    by_cases he : u = v
    · subst v
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)))
    · by_cases hf : (u,v) ∈ H
      · have hh : (u,v) ∈ R := Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨(hX u hu).1,hf⟩,rfl⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
      · by_cases hb : (v,u) ∈ H
        · have hh : (v,u) ∈ R := Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨(hX v hv).1,hb⟩,rfl⟩⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v,u),hh,rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hf,hb⟩)
  have hc := Finset.card_le_card hcover
  have hcp : (X.product X).card = X.card * X.card := Finset.card_product X X
  rw [hcp] at hc
  have h1 := Finset.card_union_le (D ∪ R ∪ R.image Prod.swap) (missing H)
  have h2 := Finset.card_union_le (D ∪ R) (R.image Prod.swap)
  have h3 := Finset.card_union_le D R
  have h4 : D.card ≤ X.card := Finset.card_image_le
  have h5 : (R.image Prod.swap).card ≤ R.card := Finset.card_image_le
  have hmiss' : (missing H).card ≤ 2*(t*t) := by simpa [Nat.mul_assoc] using hmiss
  have hq : X.card * X.card ≤ X.card + 2*(X.card*t+t*t) := by omega
  apply low_degree_class_bound X.card t
  cases hx : X.card with
  | zero => simp
  | succ a =>
    rw [hx] at hq
    simp [Nat.succ_mul, Nat.mul_succ] at hq ⊢
    omega

def prune {n : ℕ} (H : Arcs n) (S : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  S \ (lowIn H S t ∪ lowIn (reverse H) S t)
theorem card_prune {n : ℕ} (H : Arcs n) (S : Finset (Fin n)) (t : ℕ)
    (hm : (missing H).card ≤ 2*t*t) : S.card ≤ (prune H S t).card + 8*t+2 := by
  have hl := lowIn_bound H S t hm
  have hr := lowIn_bound (reverse H) S t (by simpa using hm)
  have hu := Finset.card_union_le (lowIn H S t) (lowIn (reverse H) S t)
  have hh := Finset.card_le_card_sdiff_add_card (s:=S) (t:=lowIn H S t ∪ lowIn (reverse H) S t)
  unfold prune
  omega
end OriSat
namespace OriSat
def layers {n : ℕ} (H : Arcs n) (t : ℕ) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | i+1 => prune H (layers H t i) t

theorem layer_card {n : ℕ} (H : Arcs n) (t : ℕ) (hm : (missing H).card ≤ 2*t*t) (i : ℕ) :
    n ≤ (layers H t i).card + i*(8*t+2) := by
  induction i with
  | zero => simp [layers]
  | succ i ih =>
    have h := card_prune H (layers H t i) t hm
    change n ≤ (prune H (layers H t i) t).card + (i+1)*(8*t+2)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem layer_parent {n : ℕ} (H : Arcs n) (t i : ℕ) {v : Fin n} (hv : v ∈ layers H t (i+1)) :
    v ∈ layers H t i ∧ t ≤ (incoming H (layers H t i) v).card ∧
    t ≤ (incoming (reverse H) (layers H t i) v).card := by
  obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hv
  have hh : v ∉ lowIn H (layers H t i) t ∧ v ∉ lowIn (reverse H) (layers H t i) t := by
    simpa [not_or] using hn
  refine ⟨hl,?_,?_⟩
  · by_contra! h
    exact hh.1 (Finset.mem_filter.mpr ⟨hl,h⟩)
  · by_contra! h
    exact hh.2 (Finset.mem_filter.mpr ⟨hl,h⟩)
end OriSat
namespace OriSat
def PairwiseInjective {h n : ℕ} (u : Finset (Fin h)) (f : Fin h → Fin n) :=
  ∀ x ∈ u, ∀ y ∈ u, f x = f y → x = y
def Partial {h n : ℕ} (F : Arcs h) (H : Arcs n) (U : Finset (Fin h)) (f : Fin h → Fin n) : Prop :=
  PairwiseInjective U f ∧ ∀ x ∈ U, ∀ y ∈ U, (x,y) ∈ F → (f x,f y) ∈ H
def Robust {h n : ℕ} (F : Arcs h) (J : Arcs n) (k d : ℕ) : Prop :=
  ∀ W : Finset (Fin h), W.card ≤ k → ∀ A : Fin h → Finset (Fin n),
  (∀ w ∈ W, d ≤ (A w).card) → ∃ f : Fin h → Fin n, Partial F J W f ∧ ∀ w ∈ W, f w ∈ A w
def OnlyAnchor {h : ℕ} (F : Arcs h) (U W : Finset (Fin h)) (a : Fin h) : Prop :=
  ∀ x ∈ U, ∀ w ∈ W, (x,w) ∈ F ∨ (w,x) ∈ F → x = a

theorem layer_subset {n : ℕ} (H : Arcs n) (t i : ℕ) : layers H t (i+1) ⊆ layers H t i :=
  fun _ h => (layer_parent H t i h).1

def required {h n : ℕ} (F : Arcs h) (H : Arcs n) (U : Finset (Fin h)) (S : Finset (Fin n))
    (f : Fin h → Fin n) (a w : Fin h) : Finset (Fin n) :=
  (if (a,w) ∈ F then incoming (reverse H) S (f a)
   else if (w,a) ∈ F then incoming H S (f a)
   else S) \ U.image f

theorem required_card {h n : ℕ} {F : Arcs h} {H : Arcs n} {U : Finset (Fin h)}
    {t i d : ℕ} {f : Fin h → Fin n} {a w : Fin h}
    (hv : f a ∈ layers H t (i+1)) (hdt : d+h ≤ t) :
    d ≤ (required F H U (layers H t i) f a w).card := by
  obtain ⟨hl,hi,ho⟩ := layer_parent H t i hv
  have ha : (U.image f).card ≤ h := le_trans Finset.card_image_le (by simpa using Finset.card_le_univ U)
  have hc : t ≤ (layers H t i).card := hi.trans <| Finset.card_le_card (Finset.filter_subset _ _)
  have hp (A : Finset (Fin n)) (ht : t ≤ A.card) : d ≤ (A \ U.image f).card := by
    have hh := Finset.card_le_card_sdiff_add_card (t:=U.image f) (s:=A)
    omega
  unfold required
  split_ifs
  · exact hp _ ho
  · exact hp _ hi
  · exact hp _ hc

theorem mem_required_info {h n : ℕ} {F : Arcs h} (hFo : Oriented F) {H : Arcs n} {U : Finset (Fin h)}
    {S : Finset (Fin n)} {f : Fin h → Fin n} {a w : Fin h} {z : Fin n}
    (hz : z ∈ required F H U S f a w) :
    z ∈ S ∧ z ∉ U.image f ∧ ((a,w) ∈ F → (f a,z) ∈ H) ∧ ((w,a) ∈ F → (z,f a) ∈ H) := by
  obtain ⟨hp,hu⟩ := Finset.mem_sdiff.mp hz
  split_ifs at hp with h1 h2
  · obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hp
    exact ⟨hs,hu,fun _ => mem_reverse.mp ho,fun hr => (hFo.2 _ _ h1 hr).elim⟩
  · obtain ⟨hs,ho⟩ := Finset.mem_filter.mp hp
    exact ⟨hs,hu,fun hr => (h1 hr).elim,fun _ => ho⟩
  · exact ⟨hp,hu,fun hr => (h1 hr).elim,fun hr => (h2 hr).elim⟩
end OriSat
namespace OriSat
theorem attach {h n : ℕ} (F : Arcs h) (J H : Arcs n) (ho : Oriented F)
    (hj : J ⊆ H) {k d t i : ℕ} (hr : Robust F J k d) (hdt : d+h ≤ t)
    {U W : Finset (Fin h)} (hw : W.card ≤ k) (hdis : Disjoint U W)
    {a : Fin h} (ha : a ∈ U) (hc : OnlyAnchor F U W a)
    {f : Fin h → Fin n} (hp : Partial F H U f) (hl : ∀ x ∈ U, f x ∈ layers H t (i+1)) :
    ∃ g : Fin h → Fin n, Partial F H (U ∪ W) g ∧ ∀ x ∈ U ∪ W, g x ∈ layers H t i := by
  let A := fun w => required F H U (layers H t i) f a w
  obtain ⟨q,hq,hA⟩ := hr W hw A (fun w _ => required_card (hl a ha) hdt)
  let g : Fin h → Fin n := fun x => if x ∈ U then f x else q x
  have gU (x) (hx : x ∈ U) : g x = f x := ite_eq_left hx
  have gW (w) (hw : w ∈ W) : g w = q w := ite_eq_right (fun h => Finset.disjoint_left.mp hdis h hw)
  have ihW (w) (hw : w ∈ W) := mem_required_info ho (hA w hw)
  have hne (x) (hx : x ∈ U) (w) (hw : w ∈ W) : f x ≠ q w := fun he =>
    (ihW w hw).2.1 (Finset.mem_image.mpr ⟨x,hx,he⟩)
  refine ⟨g, ⟨?_,?_⟩,?_⟩
  · intro x hx y hy he
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · rw [gU x hx,gU y hy] at he
      exact hp.1 x hx y hy he
    · rw [gU x hx,gW y hy] at he
      exact (hne _ hx _ hy he).elim
    · rw [gW x hx,gU y hy] at he
      exact (hne _ hy _ hx he.symm).elim
    · rw [gW x hx,gW y hy] at he
      exact hq.1 x hx y hy he
  · intro x hx y hy he
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · rw [gU x hx,gU y hy]
      exact hp.2 x hx y hy he
    · rw [gU x hx,gW y hy]
      obtain rfl := hc x hx y hy (.inl he)
      exact (ihW y hy).2.2.1 he
    · rw [gW x hx,gU y hy]
      obtain rfl := hc y hy x hx (.inr he)
      exact (ihW x hx).2.2.2 he
    · rw [gW x hx,gW y hy]
      exact hj (hq.2 x hx y hy he)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [gU x hx]
      exact layer_subset H t i (hl x hx)
    · rw [gW x hx]
      exact (ihW x hx).1
end OriSat
namespace OriSat
inductive Assembly {h : ℕ} (F : Arcs h) (k : ℕ) : ℕ → Finset (Fin h) → Prop where
  | start (x : Fin h) : Assembly F k 0 {x}
  | step {j U W a} : Assembly F k j U → a ∈ U → W.Nonempty → W.card ≤ k →
      Disjoint U W → OnlyAnchor F U W a → Assembly F k (j+1) (U ∪ W)

theorem assembly_size {h k j : ℕ} {F : Arcs h} {U : Finset (Fin h)} (hw : Assembly F k j U) :
    j+1 ≤ U.card := by
  induction hw with
  | start x => simp
  | @step j U W a hU ha hn hk hd hc ih =>
    rw [Finset.card_union_of_disjoint hd]
    have := Finset.card_pos.mpr hn
    omega

theorem assembly_embed {h n : ℕ} (F : Arcs h) (J H : Arcs n) (ho : Oriented F)
    (hj : J ⊆ H) {k d t : ℕ} (hr : Robust F J k d) (hdt : d+h ≤ t)
    {j U} (hw : Assembly F k j U) (i : ℕ) (hne : (layers H t (i+j)).Nonempty) :
    ∃ f : Fin h → Fin n, Partial F H U f ∧ ∀ x ∈ U, f x ∈ layers H t i := by
  induction hw generalizing i with
  | start x =>
    obtain ⟨z,hz⟩ := hne
    refine ⟨fun _ => z, ⟨?_,?_⟩,?_⟩
    · intro a ha b hb _
      have hax : a = x := Finset.mem_singleton.mp ha
      have hbx : b = x := Finset.mem_singleton.mp hb
      exact hax.trans hbx.symm
    · intro a ha b hb he
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      exact (ho.1 _ he).elim
    · intro _ _; simpa using hz
  | @step j U W a hU ha hn hk hd hc ih =>
    have hne' : (layers H t (i+1+j)).Nonempty := by
      rwa [show i+1+j = i+(j+1) by omega]
    obtain ⟨f,hf,hl⟩ := ih (i+1) hne'
    exact attach F J H ho hj hr hdt hk hd ha hc hf hl

theorem dense_embeds {h n : ℕ} (F : Arcs h) (J H : Arcs n) (ho : Oriented F)
    (hj : J ⊆ H) {k d t j : ℕ} (hr : Robust F J k d) (hdt : d+h ≤ t)
    (hw : Assembly F k j Finset.univ) (hm : (missing H).card ≤ 2*t*t)
    (hn : h*(8*t+2) < n) : Embeds F H := by
  have hjh : j ≤ h := by
    have := assembly_size hw
    simp at this
    omega
  have hcard := layer_card H t hm j
  have hjn := Nat.mul_le_mul_right (8*t+2) hjh
  have hpos : (layers H t j).card > 0 := by omega
  obtain ⟨f, hp, _⟩ := assembly_embed F J H ho hj hr hdt hw 0
    (by simpa using Finset.card_pos.mp hpos)
  refine ⟨⟨f, ?_⟩,?_⟩
  · intro x y he
    exact hp.1 x (Finset.mem_univ _) y (Finset.mem_univ _) he
  · exact fun x y he => hp.2 x (Finset.mem_univ _) y (Finset.mem_univ _) he
end OriSat
namespace OriSat
theorem deficit_count {h n : ℕ} (F : Arcs h) (J : Arcs n) (ho : Oriented F)
    (hj : Oriented J) (hf : ¬Embeds F J)
    {k d t j : ℕ} (hr : Robust F J k d) (hdt : d+h ≤ t)
    (hw : Assembly F k j Finset.univ) (hn : h*(8*t+2) < n) :
    ∃ H : Arcs n, Saturated F H ∧ 2*t*t < (missing H).card := by
  obtain ⟨H,hJ,hS⟩ := maximal_extension F J hj hf
  exact ⟨H,hS,lt_of_not_ge fun hm => hS.2.1 (dense_embeds F J H ho hJ hr hdt hw hm hn)⟩

theorem count_pairs {n : ℕ} (H : Arcs n) (ho : Oriented H) :
    n*n = n + 2*H.card + (missing H).card := by
  classical
  let D : Arcs n := Finset.univ.image fun x => (x,x)
  have memD (u v : Fin n) : (u,v) ∈ D ↔ u = v := by simp [D]
  have hD : D.card = n := by
    have hi : Function.Injective (fun x : Fin n => (x,x)) := fun a b he => congrArg Prod.fst he
    simpa [D] using Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hi
  have hRev : (reverse H).card = H.card := Finset.card_image_of_injective _ Prod.swap_injective
  have h1 : Disjoint D H := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ hx hh
    obtain rfl := (memD _ _).mp hx
    exact ho.1 _ hh
  have h2 : Disjoint (D ∪ H) (reverse H) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ hdu hh
    rcases Finset.mem_union.mp hdu with hd | he
    · obtain rfl := (memD _ _).mp hd
      exact ho.1 _ (mem_reverse.mp hh)
    · exact ho.2 u v he (mem_reverse.mp hh)
  have h3 : Disjoint (D ∪ H ∪ reverse H) (missing H) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ hdu hh
    have h : u ≠ v ∧ (u,v) ∉ H ∧ (v,u) ∉ H := (Finset.mem_filter.mp hh).2
    rcases Finset.mem_union.mp hdu with hdu | hr
    · rcases Finset.mem_union.mp hdu with hd | he
      · exact h.1 ((memD _ _).mp hd)
      · exact h.2.1 he
    · exact h.2.2 (mem_reverse.mp hr)
  have hu : D ∪ H ∪ reverse H ∪ missing H = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨u,v⟩
    simp [missing,memD]
    tauto
  have he := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
      Finset.card_union_of_disjoint h1, hD, hRev] at he
  simpa [Fintype.card_prod, two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using he.symm

theorem deficit_card {h n : ℕ} (F : Arcs h) (J : Arcs n) (ho : Oriented F)
    (hj : Oriented J) (hf : ¬Embeds F J)
    {k d t j : ℕ} (hr : Robust F J k d) (hdt : d+h ≤ t)
    (hw : Assembly F k j Finset.univ) (hn : h*(8*t+2) < n) :
    ∃ H : Arcs n, Saturated F H ∧ H.card + t*t < n.choose 2 := by
  obtain ⟨H,hs,hc⟩ := deficit_count F J ho hj hf hr hdt hw hn
  have hco := count_pairs H hs.1
  have he : n*(n-1) = n.choose 2 * 2 := by
    cases n with
    | zero => simp
    | succ q => simpa using Nat.add_one_mul_choose_eq q 1
  have hnn : n*(n-1) + n = n*n := by cases n with | zero => simp | succ q => simp [Nat.mul_add]
  have hm : 2*t*t = 2*(t*t) := Nat.mul_assoc _ _ _
  refine ⟨H,hs,?_⟩
  omega
end OriSat
namespace OriSat
def Built {h : ℕ} (F : Arcs h) (t : ℕ) (U : Finset (Fin h)) : Prop :=
  U = ∅ ∨ ∃ j, Assembly F t j U

theorem assembly_nonempty {h t j : ℕ} {F : Arcs h} {U : Finset (Fin h)} (hw : Assembly F t j U) : U.Nonempty := by
  have hh := assembly_size hw
  exact Finset.card_pos.mp (by omega)

theorem grown {h : ℕ} {F : Arcs h} {t : ℕ} {U W : Finset (Fin h)}
    {r : Fin h} (hu : Built F t U) (ha : r ∈ U) (hd : Disjoint U W)
    (hw : W.card ≤ t) (hc : OnlyAnchor F U W r) : Built F t (U ∪ W) := by
  rcases hu with hu | ⟨j,hj⟩
  · subst U; simp at ha
  · by_cases he : W.Nonempty
    · exact .inr ⟨_,hj.step ha he hw hd hc⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.union_empty]; exact .inr ⟨j,hj⟩

theorem new_root {h : ℕ} {F : Arcs h} {t : ℕ} (ht : 1 ≤ t) {U : Finset (Fin h)}
    {w : Fin h} (hu : Built F t U) (hw : w ∉ U)
    (hn : ∀ x ∈ U, (x,w) ∉ F ∧ (w,x) ∉ F) : Built F t (insert w U) := by
  rcases hu with hu | ⟨j,hj⟩
  · subst U; rw [Finset.insert_empty]; exact .inr ⟨0, Assembly.start w⟩
  · obtain ⟨a,ha⟩ := assembly_nonempty hj
    have hc : OnlyAnchor F U {w} a := by
      intro x hx v hv he
      obtain rfl := Finset.mem_singleton.mp hv
      rcases he with he | he
      · exact ((hn x hx).1 he).elim
      · exact ((hn x hx).2 he).elim
    have hd : Disjoint U {w} := Finset.disjoint_singleton_right.mpr hw
    simpa using grown (F:=F) (.inr ⟨j,hj⟩) ha hd (by simpa using ht) hc

theorem bag_step {h t : ℕ} {F : Arcs h} {U B : Finset (Fin h)} (ht : 1 ≤ t) (hu : Built F t U)
    (hb : B.card ≤ t+1) (hcap : (U ∩ B).card ≤ 1)
    (hcross : ∀ x ∈ U, ∀ w ∈ B, w ∉ U → (x,w) ∈ F ∨ (w,x) ∈ F → x ∈ B) :
    Built F t (U ∪ B) := by
  classical
  by_cases hn : (U ∩ B).Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hau,hab⟩ := Finset.mem_inter.mp ha
    have hne : (B \ U).card ≤ t := by
      have hc := Finset.card_sdiff_add_card_inter B U
      rw [Finset.inter_comm B U] at hc
      have hp := Finset.card_pos.mpr (show (U ∩ B).Nonempty from ⟨a,ha⟩)
      omega
    have hac : OnlyAnchor F U (B \ U) a := by
      intro x hx w hw he
      obtain ⟨hwb,hwu⟩ := Finset.mem_sdiff.mp hw
      exact Finset.card_le_one.mp hcap x (Finset.mem_inter.mpr ⟨hx,hcross x hx w hwb hwu he⟩) a ha
    have hd : Disjoint U (B \ U) := Finset.disjoint_left.mpr fun x hx hw => (Finset.mem_sdiff.mp hw).2 hx
    have HH := grown hu hau hd hne hac
    convert HH using 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff] ; tauto
  · by_cases hbe : B.Nonempty
    · obtain ⟨a,ha⟩ := hbe
      have hdis (x) (hx : x ∈ U) (hb : x ∈ B) : False := hn ⟨x,Finset.mem_inter.mpr ⟨hx,hb⟩⟩
      have han : a ∉ U := fun h => hdis _ h ha
      have noedge (x) (hx : x ∈ U) (w) (hw : w ∈ B) : (x,w) ∉ F ∧ (w,x) ∉ F := by
        have hnu : w ∉ U := fun h => hdis _ h hw
        exact ⟨fun he => hdis _ hx (hcross x hx w hw hnu (.inl he)),fun he => hdis _ hx (hcross x hx w hw hnu (.inr he))⟩
      have H1 := new_root ht hu han (fun x hx => noedge x hx a ha)
      have hd : Disjoint (insert a U) (B.erase a) := by
        apply Finset.disjoint_left.mpr
        intro x hx hw
        rcases Finset.mem_insert.mp hx with hx | hx
        · exact (Finset.mem_erase.mp hw).1 hx
        · exact hdis _ hx (Finset.mem_erase.mp hw).2
      have ac : OnlyAnchor F (insert a U) (B.erase a) a := by
        intro x hx w hw he
        rcases Finset.mem_insert.mp hx with hx | hx
        · exact hx
        · have hh := noedge _ hx _ (Finset.mem_erase.mp hw).2
          exact (he.elim hh.1 hh.2).elim
      have hw : (B.erase a).card ≤ t := by rw [Finset.card_erase_of_mem ha]; omega
      have H2 := grown H1 (Finset.mem_insert_self _ _) hd hw ac
      convert H2 using 1; ext x; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase] ; grind
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hbe] using hu
end OriSat
namespace OriSat
def Covers {h m : ℕ} (F : Arcs h) (V : Finset (Fin h)) (I : Finset (Fin m)) (B : Fin m → Finset (Fin h)) :=
  ∀ x ∈ V, ∀ y ∈ V, (x,y) ∈ F → ∃ i ∈ I, x ∈ B i ∧ y ∈ B i

def Peels {h m : ℕ} (I : Finset (Fin m)) (B : Fin m → Finset (Fin h)) :=
  ∀ Q ⊆ I, Q.Nonempty → ∃ z ∈ Q, ((Q.erase z).biUnion B ∩ B z).card ≤ 1

theorem built_of_peels {h m t : ℕ} {F : Arcs h} (ho : Oriented F) (ht : 1 ≤ t)
    (B : Fin m → Finset (Fin h)) (I : Finset (Fin m))
    (hB : ∀ i ∈ I, (B i).card ≤ t+1) (hp : Peels I B)
    (hc : Covers F (I.biUnion B) I B) : Built F t (I.biUnion B) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨z,hz,hcap⟩ := hp I (fun _ hx => hx) hn
      let S := (I.erase z).biUnion B
      have hs : S ∪ B z = I.biUnion B := by
        dsimp [S]
        rw [Finset.union_comm, ← Finset.biUnion_insert]
        simp [hz]
      have hSI : S ⊆ I.biUnion B := fun x hx => hs ▸ Finset.mem_union_left (B z) hx
      have hBI : B z ⊆ I.biUnion B := fun x hx => Finset.mem_biUnion.mpr ⟨z,hz,hx⟩
      have hcov : Covers F S (I.erase z) B := by
        intro x hx y hy he
        obtain ⟨a,ha,hxa,hya⟩ := hc x (hSI hx) y (hSI hy) he
        by_cases haz : a = z
        · subst a
          have heq := Finset.card_le_one.mp hcap x (Finset.mem_inter.mpr ⟨hx,hxa⟩) y (Finset.mem_inter.mpr ⟨hy,hya⟩)
          subst y; exact (ho.1 _ he).elim
        · exact ⟨a,Finset.mem_erase.mpr ⟨haz,ha⟩,hxa,hya⟩
      have hprev : Built F t S := ih (I.erase z) (Finset.erase_ssubset hz)
        (fun a ha => hB a (Finset.mem_of_mem_erase ha))
        (fun Q hQ hQn => hp Q (hQ.trans (Finset.erase_subset _ _)) hQn) hcov
      have hcross : ∀ x ∈ S, ∀ w ∈ B z, w ∉ S → (x,w) ∈ F ∨ (w,x) ∈ F → x ∈ B z := by
        intro x hx w hw hnu he
        have hxw : ∃ a ∈ I, x ∈ B a ∧ w ∈ B a := by
          rcases he with he | he
          · exact hc x (hSI hx) w (hBI hw) he
          · obtain ⟨a,ha,hhw,hhx⟩ := hc w (hBI hw) x (hSI hx) he
            exact ⟨a,ha,hhx,hhw⟩
        obtain ⟨a,ha,hhx,hhw⟩ := hxw
        by_cases haz : a = z
        · simpa [haz] using hhx
        · exact (hnu (Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr ⟨haz,ha⟩,hhw⟩)).elim
      exact hs ▸ bag_step ht hprev (hB z hz) hcap hcross
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.biUnion_empty]
      exact .inl rfl

theorem finish_isolates {h t : ℕ} {F : Arcs h} (ht : 1 ≤ t)
    (V : Finset (Fin h)) (hv : Built F t V) (hall : ∀ x y, (x,y) ∈ F → x ∈ V ∧ y ∈ V) :
    Built F t Finset.univ := by
  have grow (W : Finset (Fin h)) : Built F t (W ∪ V) := by
    induction W using Finset.induction_on with
    | empty => simpa
    | @insert w W hw ih =>
      by_cases h : w ∈ W ∪ V
      · simpa [Finset.insert_union,Finset.insert_eq_of_mem h] using ih
      · have nw := new_root ht ih h (fun x _ =>
          ⟨fun he => h (Finset.mem_union_right _ (hall x w he).2),
           fun he => h (Finset.mem_union_right _ (hall w x he).1)⟩)
        simpa [Finset.insert_union] using nw
  simpa using grow Finset.univ
end OriSat
namespace OriSat
def NoMatrix {h m : ℕ} (I : Finset (Fin m)) (B : Fin m → Finset (Fin h)) : Prop :=
  ∀ (P : Finset (Fin h)) (Q : Finset (Fin m)), Q ⊆ I → 2 ≤ Q.card → Q.card ≤ h*h+2 →
    ¬ ((∀ v ∈ P, 2 ≤ (Q.filter fun i => v ∈ B i).card) ∧ (∀ i ∈ Q, 2 ≤ (P ∩ B i).card))
theorem card_ge_two {α : Type*} [DecidableEq α] {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : 2 ≤ S.card :=
  Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
theorem matrix_linear {h m : ℕ} {I : Finset (Fin m)} {B : Fin m → Finset (Fin h)} (hm : NoMatrix I B)
    {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) {u v : Fin h} (hu : u ≠ v)
    (hui : u ∈ B i) (hvi : v ∈ B i) (huj : u ∈ B j) (hvj : v ∈ B j) : i = j := by
  by_contra hij
  let Q : Finset (Fin m) := {i,j}
  let P : Finset (Fin h) := {u,v}
  have hQ : Q ⊆ I := by intro x hx; simp [Q] at hx; rcases hx with rfl | rfl <;> assumption
  have hc : Q.card = 2 := by simp [Q,hij]
  have hbad := hm P Q hQ (by omega) (by omega)
  apply hbad
  constructor
  · intro x hx
    have huB : x ∈ B i ∧ x ∈ B j := by
      simp [P] at hx; rcases hx with rfl | rfl <;> constructor <;> assumption
    exact card_ge_two (x:=i) (y:=j) (by simp [Q,huB.1]) (by simp [Q,huB.2]) hij
  · intro a ha
    have huB : u ∈ B a ∧ v ∈ B a := by
      simp [Q] at ha; rcases ha with rfl | rfl <;> constructor <;> assumption
    exact card_ge_two (x:=u) (y:=v) (by simp [P,huB.1]) (by simp [P,huB.2]) hu

theorem peels_of_noMatrix {h m : ℕ} {I : Finset (Fin m)} {B : Fin m → Finset (Fin h)}
    (hm : NoMatrix I B) : Peels I B := by
  classical
  intro Q hQ hn
  by_contra! hfail
  let X (z : Fin m) := (Q.erase z).biUnion B ∩ B z
  have hw (z : Q) : ∃ a ∈ X z, ∃ b ∈ X z, a ≠ b :=
    Finset.one_lt_card.mp (hfail z z.property)
  choose aa ha bb hb hab using hw
  let f (z : Q) : Fin h × Fin h := (aa z,bb z)
  have hf : Function.Injective f := by
    intro i j he
    have h1 : aa i = aa j := congrArg Prod.fst he
    have h2 : bb i = bb j := congrArg Prod.snd he
    apply Subtype.ext
    apply matrix_linear hm (hQ i.property) (hQ j.property) (hab i)
      (Finset.mem_inter.mp (ha i)).2 (Finset.mem_inter.mp (hb i)).2
    · rw [h1]; exact (Finset.mem_inter.mp (ha j)).2
    · rw [h2]; exact (Finset.mem_inter.mp (hb j)).2
  have hc : Q.card ≤ h*h := by simpa using Fintype.card_le_of_injective f hf
  let P : Finset (Fin h) := Finset.univ.filter fun v => 2 ≤ (Q.filter fun i => v ∈ B i).card
  have within (i : Q) {v : Fin h} (hv : v ∈ X i) : v ∈ P := by
    obtain ⟨hprev,hvi⟩ := Finset.mem_inter.mp hv
    obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hprev
    obtain ⟨hne,hjQ⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,card_ge_two
      (Finset.mem_filter.mpr ⟨hjQ,hvj⟩) (Finset.mem_filter.mpr ⟨i.property,hvi⟩) hne⟩
  have hq2 : 2 ≤ Q.card := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨j,hj,_⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp (ha ⟨z,hz⟩)).1
    exact card_ge_two (Finset.mem_erase.mp hj).2 hz (Finset.mem_erase.mp hj).1
  apply hm P Q hQ hq2 (by omega)
  constructor
  · exact fun _ hv => (Finset.mem_filter.mp hv).2
  · intro z hz
    let i : Q := ⟨z,hz⟩
    exact card_ge_two (Finset.mem_inter.mpr ⟨within i (ha i),(Finset.mem_inter.mp (ha i)).2⟩)
      (Finset.mem_inter.mpr ⟨within i (hb i),(Finset.mem_inter.mp (hb i)).2⟩) (hab i)
end OriSat
namespace OriSeed
abbrev Label (k : ℕ) := Fin k → Fin k → Bool
abbrev Row (n k : ℕ) := (Fin k → Fin n) × Label k
end OriSeed
namespace OriSat
open OriSeed
def OnRow {n k : ℕ} (r : Row n k) (v : Fin n) := ∃ j, r.1 j = v
instance {n k : ℕ} (r : Row n k) (v : Fin n) : Decidable (OnRow r v) :=
  inferInstanceAs (Decidable (∃ j, r.1 j = v))
def NoRaw {n m k : ℕ} (h : ℕ) (rows : Fin m → Row n k) (I : Finset (Fin m)) : Prop :=
  ∀ P : Finset (Fin n), P.card ≤ h → ∀ Q : Finset (Fin m), Q ⊆ I → 2 ≤ Q.card → Q.card ≤ h*h+2 →
    ¬ ((∀ v ∈ P, 2 ≤ (Q.filter fun i => OnRow (rows i) v).card) ∧
       (∀ i ∈ Q, 2 ≤ (P.filter fun v => OnRow (rows i) v).card))
def traceBag {h n k : ℕ} (f : Fin h ↪ Fin n) (r : Row n k) : Finset (Fin h) :=
  Finset.univ.filter fun v => OnRow r (f v)
@[simp] theorem mem_traceBag {h n k : ℕ} {f : Fin h ↪ Fin n} {r : Row n k} {v : Fin h} :
    v ∈ traceBag f r ↔ OnRow r (f v) := by simp [traceBag]
theorem trace_card {h n k : ℕ} (f : Fin h ↪ Fin n) (r : Row n k) : (traceBag f r).card ≤ k := by
  have hs : (traceBag f r).map f ⊆ (Finset.univ.image r.1) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj⟩ := mem_traceBag.mp hv
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  simpa using hc

theorem noMatrix_trace {h n m k : ℕ} {rows : Fin m → Row n k} {I : Finset (Fin m)}
    (hr : NoRaw h rows I) (f : Fin h ↪ Fin n) : NoMatrix I (fun i => traceBag f (rows i)) := by
  classical
  intro P Q hQI hQ2 hQB hbad
  apply hr (P.map f) (by simpa using Finset.card_le_univ P) Q hQI hQ2 hQB
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    simpa using hbad.1 v hv
  · intro i hi
    have hh := hbad.2 i hi
    have hs : (P ∩ traceBag f (rows i)).map f ⊆ (P.map f).filter fun v => OnRow (rows i) v := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hp,hr⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v,hp,rfl⟩,mem_traceBag.mp hr⟩
    exact hh.trans (by simpa using Finset.card_le_card hs)
theorem raw_linear {h n m k : ℕ} (hh : 2 ≤ h) {rows : Fin m → Row n k} {I : Finset (Fin m)}
    (hr : NoRaw h rows I) {i j : Fin m} (hi : i ∈ I) (hj : j ∈ I) {x y : Fin n} (hne : x ≠ y)
    (hxi : OnRow (rows i) x) (hyi : OnRow (rows i) y)
    (hxj : OnRow (rows j) x) (hyj : OnRow (rows j) y) : i = j := by
  classical
  by_contra hij
  let P : Finset (Fin n) := {x,y}
  let Q : Finset (Fin m) := {i,j}
  have hP : P.card = 2 := by simp [P,hne]
  have hQ : Q.card = 2 := by simp [Q,hij]
  have hQI : Q ⊆ I := by intro a ha; simp [Q] at ha; rcases ha with rfl | rfl <;> assumption
  apply hr P (by omega) Q hQI (by omega) (by omega)
  constructor
  · intro w hw
    have hz : OnRow (rows i) w ∧ OnRow (rows j) w := by
      simp [P] at hw; rcases hw with rfl | rfl <;> constructor <;> assumption
    exact card_ge_two (x:=i) (y:=j) (by simp [Q,hz.1]) (by simp [Q,hz.2]) hij
  · intro a ha
    have hz : OnRow (rows a) x ∧ OnRow (rows a) y := by
      simp [Q] at ha; rcases ha with rfl | rfl <;> constructor <;> assumption
    exact card_ge_two (x:=x) (y:=y) (by simp [P,hz.1]) (by simp [P,hz.2]) hne

def Arrow {k : ℕ} (L : Label k) (a b : Fin k) : Prop :=
  (a < b ∧ L a b = true) ∨ (b < a ∧ L b a = false)
theorem Arrow.ne {k : ℕ} {L : Label k} {a b : Fin k} (H : Arrow L a b) : a ≠ b := by
  rcases H with ⟨hh,_⟩ | ⟨hh,_⟩ <;> omega
theorem Arrow.asymm {k : ℕ} {L : Label k} {a b : Fin k} (H : Arrow L a b) : ¬ Arrow L b a := by
  intro hr
  rcases H with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hr with ⟨_,_⟩ | ⟨_,_⟩ <;> grind
noncomputable def plant {n m k : ℕ} (rows : Fin m → Row n k) (I : Finset (Fin m)) : Arcs n := by
  classical
  exact Finset.univ.filter fun (p : Fin n × Fin n) =>
    ∃ i ∈ I, ∃ a b, (rows i).1 a = p.1 ∧ (rows i).1 b = p.2 ∧ Arrow (rows i).2 a b
@[simp] theorem mem_plant {n m k : ℕ} {rows : Fin m → Row n k} {I : Finset (Fin m)} {x y : Fin n} :
    (x,y) ∈ plant rows I ↔ ∃ i ∈ I, ∃ a b, (rows i).1 a = x ∧ (rows i).1 b = y ∧ Arrow (rows i).2 a b := by
  classical
  simp [plant]
theorem plant_oriented {h n m k : ℕ} (hh : 2 ≤ h) {rows : Fin m → Row n k} {I : Finset (Fin m)}
    (hi : ∀ i ∈ I, Function.Injective (rows i).1) (hr : NoRaw h rows I) : Oriented (plant rows I) := by
  constructor
  · intro x hx
    obtain ⟨i,ii,a,b,ha,hb,hab⟩ := mem_plant.mp hx
    exact hab.ne (hi i ii (ha.trans hb.symm))
  · intro x y he he'
    obtain ⟨i,ii,a,b,hax,hby,hab⟩ := mem_plant.mp he
    obtain ⟨j,jj,c,d,hcy,hdx,hcd⟩ := mem_plant.mp he'
    have hne : x ≠ y := fun eq => hab.ne (hi i ii (hax.trans (eq.trans hby.symm)))
    obtain rfl := raw_linear hh hr ii jj hne ⟨_,hax⟩ ⟨_,hby⟩ ⟨_,hdx⟩ ⟨_,hcy⟩
    have hbc := hi _ ii (hby.trans hcy.symm)
    have had := hi _ ii (hax.trans hdx.symm)
    subst c; subst d
    exact hab.asymm hcd
end OriSat
namespace OriSat
open OriSeed
def HasAssembly {h : ℕ} (F : Arcs h) (t : ℕ) := ∃ j, Assembly F t j Finset.univ
theorem some_assembly {h : ℕ} (F : Arcs h) (hh : 1 ≤ h) : ∃ t, HasAssembly F t := by
  let a : Fin h := ⟨0,by omega⟩
  let W := (Finset.univ : Finset (Fin h)).erase a
  have hd : Disjoint {a} W := by simp [W]
  have hw : W.card ≤ h := by simpa using Finset.card_le_univ W
  have hc : OnlyAnchor F {a} W a := fun x hx _ _ _ => Finset.mem_singleton.mp hx
  have hb := grown (F:=F) (t:=h) (U:={a}) (.inr ⟨0,Assembly.start a⟩) (Finset.mem_singleton_self a) hd hw hc
  have he : {a} ∪ W = (Finset.univ : Finset (Fin h)) := by ext x; simp [W]
  rw [he] at hb
  rcases hb with hem | ⟨j,hj⟩
  · have := Finset.mem_univ a; rw [hem] at this; simp at this
  · exact ⟨h,j,hj⟩

theorem plant_free {h n m k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {F : Arcs h}
    (ho : Oriented F) (hmin : ¬ HasAssembly F (k-1))
    {rows : Fin m → Row n k} {I : Finset (Fin m)} (hr : NoRaw h rows I) : ¬ Embeds F (plant rows I) := by
  intro he
  obtain ⟨f,hf⟩ := he
  let B := fun i => traceBag f (rows i)
  let V := I.biUnion B
  have hcov (x y) (hex : (x,y) ∈ F) : ∃ i ∈ I, x ∈ B i ∧ y ∈ B i := by
    obtain ⟨i,hi,a,b,hax,hby,_⟩ := mem_plant.mp (hf _ _ hex)
    exact ⟨i,hi,mem_traceBag.mpr ⟨a,hax⟩,mem_traceBag.mpr ⟨b,hby⟩⟩
  have hc : Covers F V I B := fun x _ y _ he => hcov x y he
  have hall (x y) (hex : (x,y) ∈ F) : x ∈ V ∧ y ∈ V := by
    obtain ⟨i,hi,hx,hy⟩ := hcov _ _ hex
    exact ⟨Finset.mem_biUnion.mpr ⟨i,hi,hx⟩,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩⟩
  have hb : ∀ i ∈ I, (B i).card ≤ (k-1)+1 := by
    intro i _
    have := trace_card f (rows i); dsimp [B]; omega
  have hp := built_of_peels ho (show 1 ≤ k-1 by omega) B I hb (peels_of_noMatrix (noMatrix_trace hr f)) hc
  rcases finish_isolates (by omega) V hp hall with hem | hdone
  · have ix : Fin h := ⟨0,by omega⟩
    have := Finset.mem_univ ix; rw [hem] at this; simp at this
  · exact hmin hdone

def RawHit {n m k : ℕ} (rows : Fin m → Row n k) (I : Finset (Fin m)) (d : ℕ) : Prop :=
  ∀ sets : Fin k → Finset (Fin n), (∀ j, d ≤ (sets j).card) → ∀ A : Label k,
    ∃ i ∈ I, (rows i).2 = A ∧ ∀ j, (rows i).1 j ∈ sets j

theorem robust_of_hit {h n m k d : ℕ} {F : Arcs h} (ho : Oriented F) (hn : 0 < n)
    {rows : Fin m → Row n k} {I : Finset (Fin m)} (hi : ∀ i ∈ I, Function.Injective (rows i).1)
    (hhit : RawHit rows I d) : Robust F (plant rows I) k d := by
  classical
  intro W hw A hA
  let z : Fin n := ⟨0,hn⟩
  by_cases hne : W.Nonempty
  · have : Nonempty W := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    let c : W ↪ Fin k := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (by simpa using hw))
    let p : Fin k → W := Function.invFun c
    have hpc (w : W) : p (c w) = w := Function.leftInverse_invFun c.injective w
    let L : Label k := fun i j => decide ((((p i : W) : Fin h),((p j : W) : Fin h)) ∈ F)
    obtain ⟨i,hIi,hL,hrows⟩ := hhit (fun j => A (p j)) (fun j => hA _ (p j).property) L
    let q := fun x : Fin h => if hv : x ∈ W then (rows i).1 (c ⟨x,hv⟩) else z
    have hq (w : W) : q w = (rows i).1 (c w) := by simp [q,w.property]
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro x hx y hy he
      let u : W := ⟨x,hx⟩; let v : W := ⟨y,hy⟩
      change q u = q v at he
      rw [hq u,hq v] at he
      exact congrArg Subtype.val (c.injective (hi i hIi he))
    · intro x hx y hy he
      let u : W := ⟨x,hx⟩; let v : W := ⟨y,hy⟩
      change (q u,q v) ∈ plant rows I
      rw [hq u,hq v]
      apply mem_plant.mpr
      refine ⟨i,hIi,c u,c v,rfl,rfl,?_⟩
      rw [hL]
      rcases lt_trichotomy (c u) (c v) with hh | hh | hh
      · exact .inl ⟨hh,by simp [L,hpc,u,v,he]⟩
      · have hxy : x = y := congrArg Subtype.val (c.injective hh)
        subst y; exact (ho.1 _ he).elim
      · exact .inr ⟨hh,by simp [L,hpc,u,v,ho.2 x y he]⟩
    · intro x hx
      let w : W := ⟨x,hx⟩
      change q w ∈ A w
      rw [hq w]
      simpa only [hpc] using hrows (c w)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨fun _ => z,⟨?_,?_⟩,?_⟩ <;> simp [PairwiseInjective]
end OriSat
namespace OriSat
open OriSeed
def HasRaw (h k n d : ℕ) : Prop :=
  ∃ (m : ℕ) (rows : Fin m → Row n k) (I : Finset (Fin m)),
    (∀ i ∈ I, Function.Injective (rows i).1) ∧ RawHit rows I d ∧ NoRaw h rows I

theorem small_seed {h n k d : ℕ} (F : Arcs h) (ho : Oriented F)
    (hk : k ≤ 1) (hn : 0 < n) (hd : 0 < d) : Robust F (∅ : Arcs n) k d := by
  intro W hw A hA
  by_cases hnW : W.Nonempty
  · obtain ⟨w,hwW⟩ := hnW
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hd (hA w hwW))
    have same (x) (hx : x ∈ W) : x = w := Finset.card_le_one.mp (hw.trans hk) _ hx _ hwW
    refine ⟨fun _ => z,⟨?_,?_⟩,?_⟩
    · exact fun x hx y hy _ => (same x hx).trans (same y hy).symm
    · intro x hx y hy he
      obtain rfl := same x hx; obtain rfl := same y hy
      exact (ho.1 _ he).elim
    · intro x hx; rwa [same x hx]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnW]
    refine ⟨fun _ => ⟨0,hn⟩,⟨?_,?_⟩,?_⟩ <;> simp [PairwiseInjective]

theorem finite_from_raw {h n k d t : ℕ} (F : Arcs h) (ho : Oriented F) (hhas : F.Nonempty)
    (hh : 2 ≤ h) (hd : 0 < d) (ht : d+h ≤ t) (hn : h*(8*t+2)<n)
    (hw : HasAssembly F k) (hm : ∀ i < k, ¬HasAssembly F i)
    (hr : 2 ≤ k → HasRaw h k n d) :
    ∃ H : Arcs n, Saturated F H ∧ H.card + t*t < n.choose 2 := by
  obtain ⟨j,hj⟩ := hw
  by_cases hk : 2 ≤ k
  · obtain ⟨m,rows,I,hi,hb,hr⟩ := hr hk
    let J := plant rows I
    have hJ : Oriented J := plant_oriented hh hi hr
    have hf : ¬Embeds F J := plant_free hh hk ho (hm (k-1) (by omega)) hr
    exact deficit_card F J ho hJ hf (robust_of_hit ho (by omega) hi hb) ht hj hn
  · let J : Arcs n := ∅
    have hJ : Oriented J := by simp [Oriented,J]
    have hf : ¬Embeds F J := by
      intro he
      obtain ⟨f,hf⟩ := he
      obtain ⟨⟨x,y⟩,hh⟩ := hhas
      exact Finset.notMem_empty _ (hf x y hh)
    exact deficit_card F J ho hJ hf (small_seed F ho (by omega) (by omega) hd) ht hj hn

def SeedPrinciple : Prop :=
  ∀ (h k K : ℕ), 2 ≤ h → 2 ≤ k → 1 ≤ K →
    ∃ N : ℕ, ∀ n ≥ N, HasRaw h k n (n / K)

theorem universal_of_seed (seed : SeedPrinciple) {h : ℕ} (F : Arcs h) (ho : Oriented F) (ha : F.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Arcs n, Saturated F H ∧
      H.card + (n / (20*(h+1)))^2 < n.choose 2 := by
  classical
  have hh : 2 ≤ h := by
    obtain ⟨⟨x,y⟩,he⟩ := ha
    have hn : x ≠ y := by intro h; subst y; exact ho.1 x he
    have hc := card_ge_two (S:=Finset.univ) (Finset.mem_univ x) (Finset.mem_univ y) hn
    simpa using hc
  let k := Nat.find (some_assembly F (by omega : 1 ≤ h))
  have hk : HasAssembly F k := Nat.find_spec _
  have hmin (i) (hi : i < k) : ¬HasAssembly F i := Nat.find_min _ hi
  let K := 20*(h+1)
  have hK : 0 < K := by dsimp [K]; omega
  have hev : ∃ N, ∀ n ≥ N, 2 ≤ k → HasRaw h k n (n/(K*2)) := by
    by_cases h2 : 2 ≤ k
    · obtain ⟨N,hN⟩ := seed h k (K*2) hh h2 (by omega)
      exact ⟨N,fun n hn _ => hN n hn⟩
    · exact ⟨0,fun _ _ h2' => (h2 h2').elim⟩
  obtain ⟨N,hN⟩ := hev
  refine ⟨max N ((2*(h+1))*K),?_⟩
  intro n hn
  have hlN := le_trans (le_max_left N _) hn
  have hl := le_trans (le_max_right N _) hn
  let t := n/K
  have ht : 2*(h+1) ≤ t := (Nat.le_div_iff_mul_le hK).mpr hl
  have htn : t*K ≤ n := Nat.div_mul_le_self n K
  have hden : h*(8*t+2)<n := by dsimp [K] at htn; nlinarith
  have hd : n/(K*2)=t/2 := (Nat.div_div_eq_div_mul n K 2).symm
  have h1 : 0 < n/(K*2) := by omega
  have hhdt : n/(K*2)+h ≤ t := by omega
  obtain ⟨H,hS,hc⟩ := finite_from_raw F ho ha hh h1 hhdt hden hk hmin (hN n hlN)
  exact ⟨H,hS,by simpa [t,K,pow_two] using hc⟩
end OriSat
