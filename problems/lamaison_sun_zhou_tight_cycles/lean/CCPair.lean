module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCRanks
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCComplementRank
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

theorem cc_unphys_phys_mod (k r t : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r)) :
    ccUnphys k r (ccPhys k r t)=t%ccN k r := by
  unfold ccPhys ccUnphys
  rw [Nat.mod_mul_mod,mul_assoc,←Nat.mul_mod_mod,cc_inv_mul k r hr hc,Nat.mul_one]

theorem cc_unphys_mod (k r i : ℕ) : ccUnphys k r (i%ccN k r)=ccUnphys k r i := by
  unfold ccUnphys
  rw [Nat.mod_mul_mod]

theorem cc_unphys_k (k r : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r)) :
    ccUnphys k r k=1 := by
  calc
    _ = ccUnphys k r (ccPhys k r 1) := congrArg (ccUnphys k r) (cc_phys_one k r hr).symm
    _ = 1 := cc_unphys_phys k r 1 hr hc (by unfold ccN;omega)

theorem cc_unphys_phys_add (k r t b : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r)) :
    ccUnphys k r ((ccPhys k r t+b)%ccN k r)=(t+ccUnphys k r b)%ccN k r := by
  rw [cc_unphys_mod,cc_unphys_add,cc_unphys_phys_mod k r t hr hc,Nat.mod_add_mod]

theorem cc_unphys_phys_k_add (k r t d : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r))
    (hd : d<ccN k r) :
    ccUnphys k r ((ccPhys k r t+(k+ccPhys k r d))%ccN k r)=(t+1+d)%ccN k r := by
  rw [cc_unphys_phys_add k r t _ hr hc,cc_unphys_add,cc_unphys_k k r hr hc,
    cc_unphys_phys k r d hr hc hd,Nat.add_mod_mod,Nat.add_assoc]

noncomputable def ccPhysicalP (k r : ℕ) (P : ℕ→ℕ) (i : ℕ) : ℕ := P (ccUnphys k r i)

theorem ccPhysicalP_order (k r : ℕ) (hr : 2 ≤ r) (hc : Nat.Coprime k (ccN k r))
    (P : ℕ→ℕ) (hB : ∀ t<ccN k r,1 ≤ P t ∧ P t≤ccN k r)
    (hI : ∀ a b, a<ccN k r→b<ccN k r→P a=P b→a=b) :
    LSZTightCycles.GeneralCycle.RankOrder (ccN k r) (ccPhysicalP k r P) := by
  constructor
  · intro i
    exact hB _ (cc_unphys_lt k r i.val hr)
  · intro i j h
    apply Fin.ext
    have H := hI (ccUnphys k r i.val) (ccUnphys k r j.val)
      (cc_unphys_lt k r i.val hr) (cc_unphys_lt k r j.val hr) h
    have H' := congrArg (ccPhys k r) H
    rwa [cc_phys_unphys k r i.val hr hc i.isLt,cc_phys_unphys k r j.val hr hc j.isLt] at H'

theorem cc_omit_first_set (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) :
    Finset.Ico k (ccN k r)=insert k ((ccD k r).image (fun d=>k+ccPhys k r d)) := by
  ext b
  simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨hb1,hb2⟩
    by_cases h : b=k
    · exact Or.inl h
    · right
      let a := b-k
      let d := ccUnphys k r a
      have ha : a<r := by dsimp [a];unfold ccN at hb2;omega
      have hapos : 1 ≤ a := by dsimp [a];omega
      have he := cc_phys_unphys k r a hr hc (by unfold ccN;omega)
      refine ⟨d,(ccD_mem_iff k r _ hk hr).mpr ⟨cc_unphys_lt k r a hr,?_⟩,?_⟩
      · dsimp [d]; rw [he]; exact ⟨hapos,ha⟩
      · dsimp [d]; rw [he]; dsimp [a];omega
  · rintro (rfl|⟨d,hd,rfl⟩)
    · exact ⟨by omega,by unfold ccN;omega⟩
    · have H := (ccD_mem k r d).mp hd
      exact ⟨by omega,by unfold ccN;omega⟩

theorem cc_omit_second_set (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) :
    Finset.Ico k (ccN k r)=insert (ccN k r-1) ((ccD k r).image (fun d=>k+ccPhys k r d-1)) := by
  ext b
  simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro ⟨hb1,hb2⟩
    by_cases h : b=ccN k r-1
    · exact Or.inl h
    · right
      let a := b+1-k
      let d := ccUnphys k r a
      have ha : a<r := by dsimp [a];unfold ccN at *;omega
      have hapos : 1 ≤ a := by dsimp [a];omega
      have he := cc_phys_unphys k r a hr hc (by unfold ccN;omega)
      refine ⟨d,(ccD_mem_iff k r _ hk hr).mpr ⟨cc_unphys_lt k r a hr,?_⟩,?_⟩
      · dsimp [d]; rw [he]; exact ⟨hapos,ha⟩
      · dsimp [d]; rw [he]; dsimp [a];omega
  · rintro (rfl|⟨d,hd,rfl⟩)
    · exact ⟨by unfold ccN;omega,by unfold ccN;omega⟩
    · have H := (ccD_mem k r d).mp hd
      exact ⟨by omega,by unfold ccN;omega⟩

theorem cc_filter_insert_card {s : Finset ℕ} (a : ℕ) (ha : a∉s) (p : ℕ→Prop)
    [DecidablePred p] :
    ((insert a s).filter p).card=(if p a then 1 else 0)+(s.filter p).card := by
  by_cases H : p a
  · rw [Finset.filter_insert,ite_eq_left H,Finset.card_insert_of_notMem]
    · simp [H,Nat.add_comm]
    · exact fun h => ha (Finset.mem_filter.mp h).1
  · rw [Finset.filter_insert,ite_eq_right H]
    simp [H]

theorem cc_filter_image_card {s : Finset ℕ} {f : ℕ→ℕ} (hf : Set.InjOn f s)
    (p : ℕ→Prop) [DecidablePred p] :
    ((s.image f).filter p).card=(s.filter (fun x=>p (f x))).card := by
  have E : (s.image f).filter p=(s.filter (fun x=>p (f x))).image f := by
    ext x; simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hp⟩; exact ⟨y,⟨hy,hp⟩,rfl⟩
    · rintro ⟨y,⟨hy,hp⟩,rfl⟩; exact ⟨⟨y,hy,rfl⟩,hp⟩
  rw [E,Finset.card_image_of_injOn]
  intro a ha b hb he
  exact hf (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he

def ccMidCount (k r : ℕ) (P : ℕ→ℕ) (t c : ℕ) : ℕ :=
  ((ccD k r).filter (fun d=>P ((t+1+d)%ccN k r)<c)).card

theorem cc_first_omit_count (k r : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ) (t c : ℕ) :
    ((Finset.Ico k (ccN k r)).filter
      (fun b=>ccPhysicalP k r P ((ccPhys k r t+b)%ccN k r)<c)).card =
    (if P ((t+1)%ccN k r)<c then 1 else 0)+ccMidCount k r P t c := by
  rw [cc_omit_first_set k r hk hr hc,cc_filter_insert_card]
  · have H : Set.InjOn (fun d=>k+ccPhys k r d) (ccD k r) := by
      intro a ha b hb he
      apply cc_phys_inj k r a b hr hc (by have := (ccD_mem k r a).mp ha;omega)
        (by have := (ccD_mem k r b).mp hb;omega)
      dsimp at he;omega
    rw [cc_filter_image_card H]
    unfold ccPhysicalP ccMidCount
    rw [cc_unphys_phys_add k r t k hr hc,cc_unphys_k k r hr hc]
    congr 1
    congr 1
    ext d
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hd,hp⟩
    · rw [cc_unphys_phys_k_add k r t d hr hc (by have := (ccD_mem k r d).mp hd;omega)] at hp
      exact ⟨hd,hp⟩
    · rw [cc_unphys_phys_k_add k r t d hr hc (by have := (ccD_mem k r d).mp hd;omega)]
      exact ⟨hd,hp⟩
  · intro H
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp H
    have H' := (ccD_mem k r d).mp hd
    omega

theorem cc_second_omit_count (k r : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ) (t c : ℕ) (ht : t<ccN k r) :
    ((Finset.Ico k (ccN k r)).filter
      (fun b=>ccPhysicalP k r P ((((ccPhys k r t+1)%ccN k r)+b)%ccN k r)<c)).card =
    (if P t<c then 1 else 0)+ccMidCount k r P t c := by
  rw [cc_omit_second_set k r hk hr hc,cc_filter_insert_card]
  · have H : Set.InjOn (fun d=>k+ccPhys k r d-1) (ccD k r) := by
      intro a ha b hb he
      apply cc_phys_inj k r a b hr hc (by have := (ccD_mem k r a).mp ha;omega)
        (by have := (ccD_mem k r b).mp hb;omega)
      have := (ccD_mem k r a).mp ha
      have := (ccD_mem k r b).mp hb
      dsimp at he;omega
    rw [cc_filter_image_card H]
    unfold ccPhysicalP ccMidCount
    have hE : (((ccPhys k r t+1)%ccN k r+(ccN k r-1))%ccN k r)=ccPhys k r t := by
      rw [Nat.mod_add_mod]
      rw [show ccPhys k r t+1+(ccN k r-1)=ccPhys k r t+ccN k r by unfold ccN;omega]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (cc_phys_lt k r t hr)]
    rw [hE,cc_unphys_phys k r t hr hc ht]
    congr 1
    congr 1
    ext d
    simp only [Finset.mem_filter]
    have aux (hd : d∈ccD k r) :
      ccUnphys k r (((ccPhys k r t+1)%ccN k r+(k+ccPhys k r d-1))%ccN k r)=(t+1+d)%ccN k r := by
        rw [Nat.mod_add_mod,show ccPhys k r t+1+(k+ccPhys k r d-1)=ccPhys k r t+(k+ccPhys k r d) by omega]
        exact cc_unphys_phys_k_add k r t d hr hc (by have := (ccD_mem k r d).mp hd;omega)
    constructor <;> rintro ⟨hd,hp⟩
    · rw [aux hd] at hp;exact ⟨hd,hp⟩
    · rw [aux hd];exact ⟨hd,hp⟩
  · intro H
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp H
    have H' := (ccD_mem k r d).mp hd
    unfold ccN at *
    omega

theorem cc_rankPair_chain (k r : ℕ) (hk : 3 ≤ k) (hr : 2 ≤ r)
    (hc : Nat.Coprime k (ccN k r)) (P : ℕ→ℕ)
    (hP : LSZTightCycles.GeneralCycle.RankOrder (ccN k r) (ccPhysicalP k r P))
    (t : ℕ) (ht : t<ccN k r) :
    LSZTightCycles.GeneralCycle.rankPair k (ccPhysicalP k r P) ⟨ccPhys k r t,cc_phys_lt k r t hr⟩ =
      (P t-(if P ((t+1)%ccN k r)<P t then 1 else 0)-ccMidCount k r P t (P t),
       P ((t+1)%ccN k r)-(if P t<P ((t+1)%ccN k r) then 1 else 0)-
         ccMidCount k r P t (P ((t+1)%ccN k r))) := by
  rw [LSZTightCycles.GeneralCycle.rankPair_eq_rankAt hk (by unfold ccN;omega)]
  let i : Fin (ccN k r) := ⟨ccPhys k r t,cc_phys_lt k r t hr⟩
  let j : Fin (ccN k r) := ⟨(i.val+1)%ccN k r, Nat.mod_lt _ (by unfold ccN;omega)⟩
  change (LSZTightCycles.GeneralCycle.rankAt _ _ _ i.val 0,LSZTightCycles.GeneralCycle.rankAt _ _ _ j.val (k-1))=_
  rw [LSZTightCycles.GeneralCycle.rankAt_omitted (by unfold ccN;omega) hP i 0,
    LSZTightCycles.GeneralCycle.rankAt_omitted (by unfold ccN;omega) hP j (k-1)]
  have e1 : ccPhysicalP k r P ((i.val+0)%ccN k r)=P t := by
    dsimp [i,ccPhysicalP]
    rw [cc_unphys_mod,cc_unphys_phys k r t hr hc ht]
  have e2 : ccPhysicalP k r P ((j.val+(k-1))%ccN k r)=P ((t+1)%ccN k r) := by
    dsimp [j,i,ccPhysicalP]
    rw [Nat.mod_add_mod,show ccPhys k r t+1+(k-1)=ccPhys k r t+k by omega,
      cc_unphys_phys_add k r t k hr hc,cc_unphys_k k r hr hc]
  rw [e1,e2]
  dsimp [i,j]
  rw [cc_first_omit_count k r hr (by omega) hc P t (P t),
    cc_second_omit_count k r hr (by omega) hc P t _ ht,Nat.sub_sub,Nat.sub_sub]
end LSZTightCycles.ShortCycle
