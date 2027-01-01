module
public import problems.chouinard_graphical_balanced.lean.ConcreteCheck
public import Mathlib.Tactic
@[expose] public section
open Finset
namespace Chouinard

def rawBound : RawGraph → Nat
  | [] => 0
  | (a,b)::g => max (max a.val b.val+1) (rawBound g)

theorem rawBound_mem (g : RawGraph) (e : Fin 16 × Fin 16) (he : e ∈ g) :
    e.1.val < rawBound g ∧ e.2.val < rawBound g := by
  induction g with
  | nil => simp at he
  | cons hd tl ih =>
    rcases List.mem_cons.mp he with h|h
    · subst hd
      rcases e with ⟨a,b⟩
      simp only [rawBound]
      omega
    · have h' := ih h
      rcases hd with ⟨a,b⟩
      simp only [rawBound]
      omega

def normalPair (s : Nat) (a b : Fin 16) : Prop :=
  a < b ∧ (b.val < s ∨ (a.val < s ∧ b.val=s) ∨ (a.val=s ∧ b.val=s+1))

instance (s : Nat) (a b : Fin 16) : Decidable (normalPair s a b) := by
  unfold normalPair
  infer_instance

theorem swap_preserves_low (s : Nat) (a b : Fin 16) (ha : s ≤ a.val)
    (hb : s ≤ b.val) (x : Fin 16) (hx : x.val < s) : Equiv.swap a b x = x := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro heq
  · rw [heq] at hx
    omega
  · rw [heq] at hx
    omega

theorem normalize_pair (s : Nat) (hs : s+2 ≤ 16) (a b : Fin 16) (hab : a<b) :
    ∃ (p : Equiv.Perm (Fin 16)) (c d : Fin 16),
      normalPair s c d ∧ p a=c ∧ p b=d ∧ ∀ x : Fin 16, x.val<s → p x=x := by
  let c₀ : Fin 16 := ⟨s,by omega⟩
  let d₀ : Fin 16 := ⟨s+1,by omega⟩
  by_cases hb : b.val < s
  · exact ⟨Equiv.refl _,a,b,⟨hab,Or.inl hb⟩,rfl,rfl,fun _ _ => rfl⟩
  by_cases ha : a.val < s
  · refine ⟨Equiv.swap b c₀,a,c₀,⟨ha,Or.inr (Or.inl ⟨ha,rfl⟩)⟩,?_,by simp,?_⟩
    · exact swap_preserves_low s b c₀ (by omega) (by rfl) a ha
    · intro x hx
      exact swap_preserves_low s b c₀ (by omega) (by rfl) x hx
  let p₁ := Equiv.swap a c₀
  let b' := p₁ b
  have hc : p₁ a = c₀ := by simp [p₁]
  have hbc : b' ≠ c₀ := by
    intro he
    have := p₁.injective (he.trans hc.symm)
    exact (ne_of_lt hab) this.symm
  have hblow : s ≤ b'.val := by
    by_contra hn
    have hfixed : p₁ b' = b' := swap_preserves_low s a c₀ (by omega) (by rfl) _ (by omega)
    have hsame : b = b' := p₁.injective (show p₁ b = p₁ b' by rw [hfixed])
    rw [← hsame] at hn
    omega
  let p₂ := Equiv.swap b' d₀
  have hcd : c₀ ≠ d₀ := by
    intro h
    have h' := congrArg Fin.val h
    change s=s+1 at h'
    omega
  refine ⟨p₁.trans p₂,c₀,d₀,⟨by exact Nat.lt_succ_self s,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,?_,?_,?_⟩
  · change p₂ (p₁ a)=c₀
    rw [hc]
    exact Equiv.swap_apply_of_ne_of_ne hbc.symm hcd
  · change p₂ b'=d₀
    simp [p₂]
  · intro x hx
    change p₂ (p₁ x)=x
    rw [swap_preserves_low s a c₀ (by omega) (by rfl) x hx]
    exact swap_preserves_low s b' d₀ hblow (by change s≤s+1; omega) x hx

theorem normalize_extension (g : RawGraph) (hs : rawBound g+2≤16)
    (a b : Fin 16) (hab : a<b) :
    ∃ (p : Equiv.Perm (Fin 16)) (c d : Fin 16),
      normalPair (rawBound g) c d ∧
      relabel p (rawGraph ((a,b)::g)) = rawGraph ((c,d)::g) ∧
      relabel p (rawGraph g) = rawGraph g := by
  obtain ⟨p,c,d,hn,hpa,hpb,hp⟩ := normalize_pair _ hs a b hab
  have hmap : g.map (fun e => (p e.1,p e.2)) = g := by
    conv_rhs => rw [← List.map_id g]
    apply List.map_congr_left
    intro e he
    obtain ⟨ha,hb⟩ := rawBound_mem g e he
    simp [hp e.1 ha,hp e.2 hb]
  exact ⟨p,c,d,hn,by rw [rawGraph_relabel_perm]; simp [hpa,hpb,hmap],
    by rw [rawGraph_relabel_perm,hmap]⟩

theorem rawGraph_cons (a b : Fin 16) (h : a≠b) (g : RawGraph) :
    rawGraph ((a,b)::g) = insert ⟨{a,b},by simp [h]⟩ (rawGraph g) := by
  simp [rawGraph,rawEdge,h]

theorem relabel_comp (p q : Equiv.Perm (Fin 16)) (G : Graph 16) :
    relabel q (relabel p G) = relabel (p.trans q) G := by
  simp only [relabel_eq_map, map_map]
  congr 1
  apply Function.Embedding.ext
  intro e
  apply Subtype.ext
  change (e.val.map p.toEmbedding).map q.toEmbedding =
    e.val.map (p.trans q).toEmbedding
  simp [map_map]

end Chouinard

namespace Chouinard
open Finset

def extensionParentCheck (r i : Nat) (entries : List ExtEntry) : Bool :=
  let g := levelRaw r i
  let keys := (entries.filter (fun e => e.1 == i)).map (fun e => e.2.1)
  decide ((rawGraph g).card = r) &&
  decide (rawBound g+2≤16) &&
  (List.finRange 16).all (fun a =>
    (List.finRange 16).all (fun b =>
      if normalPair (rawBound g) a b ∧ rawGraph ((a,b)::g) ≠ rawGraph g then
        keys.contains (a,b)
      else true))

theorem extensionParent_sound (r i : Nat) (entries : List ExtEntry)
    (hc : extensionParentCheck r i entries = true) :
    (repGraph r i).card=r ∧ rawBound (levelRaw r i)+2≤16 ∧
    ∀ a b, normalPair (rawBound (levelRaw r i)) a b →
      rawGraph ((a,b)::levelRaw r i) ≠ repGraph r i →
      ∃ e ∈ entries, e.1=i ∧ e.2.1=(a,b) := by
  simp only [extensionParentCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1.1,hc.1.2,?_⟩
  intro a b hab hne
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc.2 a (List.mem_finRange a)) b (List.mem_finRange b)
  rw [ite_eq_left ⟨hab,hne⟩] at hh
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_filter, beq_iff_eq] at hh
  obtain ⟨e,⟨he,hei⟩,hp⟩ := hh
  exact ⟨e,he,hei,hp⟩

theorem concrete_reps_complete (entries : Nat → List ExtEntry)
    (hbase : 0 < (levelAt 0).size ∧ repGraph 0 0 = ∅)
    (hcheck : ∀ r<6, (entries r).all (extensionEntryCheck r) = true)
    (hcover : ∀ r<6, ∀ i<(levelAt r).size, extensionParentCheck r i (entries r) = true) :
    ∀ r≤6, ∀ G : Graph 16, G.card=r →
      ∃ i<(levelAt r).size, ∃ p, relabel p G = repGraph r i := by
  intro r
  induction r with
  | zero =>
    intro _ G hG
    rw [card_eq_zero.mp hG]
    exact ⟨0,hbase.1,Equiv.refl _,by rw [relabel_eq_map,map_empty,hbase.2]⟩
  | succ r ih =>
    intro hr G hG
    have hex : G.Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := hex
    let H := G.erase e
    have hH : H.card=r := by
      have hh := card_erase_add_one he
      change (G.erase e).card=r
      omega
    obtain ⟨i,hi,p,hp⟩ := ih (by omega) H hH
    let ep := edgePerm p e
    obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp ep.property
    have hs : ∃ c d : Fin 16, c<d ∧ ep.val={c,d} := by
      rcases lt_or_gt_of_ne hab with h|h
      · exact ⟨a,b,h,hpair⟩
      · exact ⟨b,a,h,by rw [hpair,pair_comm]⟩
    obtain ⟨a,b,hab,hpair⟩ := hs
    have heq : relabel p G = rawGraph ((a,b)::levelRaw r i) := by
      have h' : insert e H = G := insert_erase he
      rw [← h',relabel_eq_map,map_insert,←relabel_eq_map,hp,rawGraph_cons a b (ne_of_lt hab)]
      congr 1
      exact Subtype.ext hpair
    obtain ⟨_,hb,hc⟩ := extensionParent_sound r i _ (hcover r (by omega) i hi)
    obtain ⟨p',c,d,hn,hnorm,hfix⟩ := normalize_extension (levelRaw r i) hb a b hab
    have hne : rawGraph ((c,d)::levelRaw r i) ≠ repGraph r i := by
      intro heq'
      have h1 := congrArg Finset.card (hnorm.trans heq')
      rw [relabel_eq_map,card_map,←heq,relabel_eq_map,card_map] at h1
      have h2 := congrArg Finset.card hp
      rw [relabel_eq_map,card_map] at h2
      omega
    obtain ⟨ent,hent,hent1,hent2⟩ := hc c d hn hne
    obtain ⟨_,hj,p'',hiso⟩ := extensionEntryCheck_sound r ent
      (List.all_eq_true.mp (hcheck r (by omega)) ent hent)
    rw [hent1,hent2] at hiso
    refine ⟨ent.2.2.1,hj,(p.trans p').trans p'',?_⟩
    rw [←relabel_comp,←relabel_comp,heq,hnorm,hiso]

end Chouinard
