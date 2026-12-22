module

public import Lean

@[expose] public section

namespace HighGap

def AddMon (S : Nat → Prop) : Prop :=
  S 0 ∧ ∀ {a b : Nat}, S a → S b → S (a+b)

def Frobenius (S : Nat → Prop) (f : Nat) : Prop :=
  AddMon S ∧ 0 < f ∧ ¬ S f ∧ ∀ n, f < n → S n

def Sub (S T : Nat → Prop) : Prop := ∀ n, S n → T n

def Special (S : Nat → Prop) (g : Nat) : Prop :=
  ¬ S g ∧ AddMon (fun n => S n ∨ n = g)

def Pairs (T : Nat → Prop) (f : Nat) :=
  ∀ a b : Nat, a + b = f → a ≠ b → (T a ↔ ¬ T b)

def MaxMissing (T : Nat → Prop) (f : Nat) :=
  Frobenius T f ∧ ∀ U, Frobenius U f → Sub T U → Sub U T

def Flip (T : Nat → Prop) (f x n : Nat) : Prop :=
  (T n ∧ n ≠ x) ∨ n = f-x

theorem special_add {S : Nat → Prop} {g s : Nat}
    (h : Special S g) (hs : S s) (hp : 0 < s) : S (g+s) := by
  have hadd : S (g+s) ∨ g+s=g := h.2.2 (Or.inr rfl : S g ∨ g=g) (Or.inl hs)
  rcases hadd with h' | h'
  · exact h'
  · omega

theorem pair_max {T : Nat → Prop} {f : Nat}
    (hT : Frobenius T f) (hpair : Pairs T f) : MaxMissing T f := by
  refine ⟨hT, ?_⟩
  intro U hU hTU n hn
  by_cases ht : T n
  · exact ht
  have hnle : n ≤ f := by
    apply Classical.byContradiction

    intro h
    exact ht (hT.2.2.2 n (by omega))
  by_cases he : n = f-n
  · have hs : U (n+n) := hU.1.2 hn hn
    have hf : n+n = f := by omega
    exact False.elim (hU.2.2.1 (hf ▸ hs))
  · have hp : T (f-n) := by
      apply Classical.byContradiction

      intro hm
      exact ht ((hpair n (f-n) (by omega) he).2 hm)
    have hs : U (n+(f-n)) := hU.1.2 hn (hTU _ hp)
    have hf : n+(f-n)=f := by omega
    exact False.elim (hU.2.2.1 (hf ▸ hs))

theorem flip_relative {S T : Nat → Prop} {F f x : Nat}
    (hS : Frobenius S F) (hT : Frobenius T f)
    (hsub : Sub S T) (hpair : Pairs T f)
    (hx : T x) (hxs : ¬ S x) (hlow : 2*x < f)
    (hmin : ∀ t, t<x → T t → S t) :
    Frobenius (Flip T f x) f ∧ Sub S (Flip T f x) ∧ Pairs (Flip T f x) f := by
  have hp : 0 < x := by
    apply Classical.byContradiction

    intro h
    have he : x=0 := by omega
    exact hxs (he.symm ▸ hS.1.1)
  have hz : ¬ T (f-x) := (hpair x (f-x) (by omega) (by omega)).1 hx
  have hdown : ∀ t, T t → t ≠ x → Flip T f x t := fun _ h hne => Or.inl ⟨h,hne⟩
  have hstep : ∀ t, T t → t ≠ x → Flip T f x ((f-x)+t) := by
    intro t ht hne
    by_cases h0 : t=0
    · exact Or.inr (by omega)
    by_cases hgt : x<t
    · exact hdown _ (hT.2.2.2 _ (by omega)) (by omega)
    have hlt : t<x := by omega
    have hts : S t := hmin _ hlt ht
    have hzn : T ((f-x)+t) := by
      apply Classical.byContradiction

      intro hh
      have hcomp : T (x-t) := (hpair (x-t) ((f-x)+t) (by omega) (by omega)).2 hh
      have hcs : S (x-t) := hmin _ (by omega) hcomp
      have hs : S (t+(x-t)) := hS.1.2 hts hcs
      have he : t+(x-t)=x := by omega
      exact hxs (he ▸ hs)
    exact hdown _ hzn (by omega)
  refine ⟨⟨⟨hdown _ hT.1.1 (by omega), ?_⟩, hT.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb
    rcases ha with ⟨ha,hax⟩ | ha
    · rcases hb with ⟨hb,hbx⟩ | hb
      · apply hdown _ (hT.1.2 ha hb)
        intro he
        by_cases h0 : a=0
        · exact hbx (by omega)
        by_cases h0' : b=0
        · exact hax (by omega)
        have hs : S (a+b) := hS.1.2 (hmin _ (by omega) ha) (hmin _ (by omega) hb)
        exact hxs (he ▸ hs)
      · subst b
        rw [Nat.add_comm]
        exact hstep _ ha hax
    · subst a
      rcases hb with ⟨hb,hbx⟩ | hb
      · exact hstep _ hb hbx
      · subst b
        exact hdown _ (hT.2.2.2 _ (by omega)) (by omega)
  · intro h
    rcases h with ⟨hf,_⟩ | hf
    · exact hT.2.2.1 hf
    · omega
  · intro n hn
    exact hdown _ (hT.2.2.2 _ hn) (by omega)
  · intro n hn
    exact hdown _ (hsub _ hn) (fun he => hxs (he ▸ hn))
  · intro a b hab hne
    have hpab := hpair a b hab hne
    unfold Flip
    by_cases hax : a=x
    · subst a
      have hb : b=f-x := by omega
      subst b
      simp [show f-x ≠ x by omega, show x ≠ f-x by omega]
    · by_cases haz : a=f-x
      · have hb : b=x := by omega
        subst a
        subst b
        simp [show x ≠ f-x by omega] 
      · have hbx : b ≠ x := by omega
        have hbz : b ≠ f-x := by omega
        simp [hax,haz,hbx,hbz,hpab]

theorem flip_mask {S T : Nat → Prop} {F f x : Nat}
    (hF : f≤F) (hlow : 2*x<f)
    (high : ∀ g, Special S g → F<2*g) (g : Nat)
    (hg : Special S g) :
    (¬ Flip T f x g) ↔ (¬ T g ∧ g ≠ f-x) := by
  have h := high _ hg
  have hne : g ≠ x := by omega
  simp [Flip,hne]

theorem min_exists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ t, t<n → ¬ P t := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : ∃ t, t<n ∧ P t
    · obtain ⟨t, hlt, ht⟩ := hsmall
      exact ih t hlt ht
    · exact ⟨n, hn, fun t hlt ht => hsmall ⟨t,hlt,ht⟩⟩

theorem max_pairs {T : Nat → Prop} {f : Nat} (h : MaxMissing T f) :
    Pairs T f := by
  intro a b hab hne
  constructor
  · intro ha hb
    exact h.1.2.2.1 (hab ▸ h.1.1.2 ha hb)
  · intro hb
    apply Classical.byContradiction
    intro ha
    have hex : ∃ t, 2*t < f ∧ ¬ T t ∧ ¬ T (f-t) := by
      by_cases hle : a<b
      · exact ⟨a, by omega, ha, by rwa [show f-a=b by omega]⟩
      · exact ⟨b, by omega, hb, by rwa [show f-b=a by omega]⟩
    obtain ⟨x, ⟨hxlow,hx, hz⟩, hmin⟩ := min_exists _ hex
    have hxp : 0<x := by
      apply Classical.byContradiction
      intro hzero
      exact hx ((show x=0 by omega).symm ▸ h.1.1.1)
    let U : Nat → Prop := fun n => T n ∨ n=f-x
    have hUnot : ¬ U f := by
      intro hu
      rcases hu with hu | hu
      · exact h.1.2.2.1 hu
      · omega
    have hshift : ∀ t, T t → U ((f-x)+t) := by
      intro t ht
      by_cases ht0 : t=0
      · exact Or.inr (by omega)
      by_cases hgt : x<t
      · exact Or.inl (h.1.2.2.2 _ (by omega))
      by_cases he : x=t
      · exact False.elim (hx (he.symm ▸ ht))
      have hlt : t<x := by omega
      apply Or.inl
      apply Classical.byContradiction
      intro hn
      have hcx : T (x-t) := by
        apply Classical.byContradiction
        intro hcn
        exact hmin (x-t) (by omega) ⟨by omega,hcn,by
          rw [show f-(x-t)=f-x+t by omega]; exact hn⟩
      have hs := h.1.1.2 ht hcx
      exact hx ((show t+(x-t)=x by omega) ▸ hs)
    have hU : Frobenius U f := by
      refine ⟨⟨Or.inl h.1.1.1, ?_⟩,h.1.2.1,hUnot,fun n hn=>Or.inl (h.1.2.2.2 n hn)⟩
      intro v w hv hw
      rcases hv with hv|hv
      · rcases hw with hw|hw
        · exact Or.inl (h.1.1.2 hv hw)
        · subst w
          rw [Nat.add_comm]
          exact hshift _ hv
      · subst v
        rcases hw with hw|hw
        · exact hshift _ hw
        · subst w
          exact Or.inl (h.1.2.2.2 _ (by omega))
    exact hz (h.2 U hU (fun _ ht => Or.inl ht) _ (Or.inr rfl))

theorem erase_one_aux {S : Nat → Prop} {F f : Nat}
    (hS : Frobenius S F) (hF : f≤F)
    (high : ∀ g, Special S g → F<2*g)
    (N : Nat) :
    ∀ T : Nat → Prop, MaxMissing T f → Sub S T →
      (∀ y, T y → ¬ S y → f-y ≤ N) →
      ∀ g, Special S g → ¬ T g → g<f →
      ∃ U z, MaxMissing U f ∧ Sub S U ∧ Special S z ∧ ¬ T z ∧
        ∀ w, Special S w → ((¬ U w) ↔ (¬ T w ∧ w≠z)) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro T hT hsub hbound g hg hgt hgf
    have hp := max_pairs hT
    have hgh := high g hg
    have hx0 : T (f-g) := (hp (f-g) g (by omega) (by omega)).2 hgt
    have hx0not : ¬ S (f-g) := by
      intro hs
      have hsum := special_add hg hs (by omega)
      exact hT.1.2.2.1 (hsub _ ((show g+(f-g)=f by omega) ▸ hsum))
    obtain ⟨x,⟨hx,hxs⟩,hmin⟩ := min_exists (fun n => T n ∧ ¬ S n) ⟨f-g,hx0,hx0not⟩
    have hxle : x ≤ f-g := by
      apply Classical.byContradiction
      intro h
      exact hmin _ (by omega) ⟨hx0,hx0not⟩
    let V := Flip T f x
    have hxlow : 2*x<f := by omega
    have hxp : 0<x := by
      by_cases h : x=0
      · exact False.elim (hxs (h.symm ▸ hS.1.1))
      · omega
    obtain ⟨hV,hVsub,hVp⟩ := flip_relative hS hT.1 hsub hp hx hxs hxlow (fun t ht hTt => Classical.byContradiction (fun hSt => hmin t ht ⟨hTt,hSt⟩))
    have hVI := pair_max hV hVp
    by_cases hzS : Special S (f-x)
    · refine ⟨V,f-x,hVI,hVsub,hzS,?_,?_⟩
      · exact (hp x (f-x) (by omega) (by omega)).1 hx
      · intro w hw
        exact flip_mask hF hxlow high w hw
    · have hVbound : ∀ y, V y → ¬ S y → f-y ≤ f-x-1 := by
        intro y hy hyn
        rcases hy with ⟨hyt,hyx⟩ | he
        · have hxy : x<y := by
            by_cases h : y<x
            · exact False.elim (hmin _ h ⟨hyt,hyn⟩)
            · omega
          omega
        · omega
      have hgV : ¬ V g := (flip_mask hF hxlow high g hg).2 ⟨hgt, fun he => hzS (he ▸ hg)⟩
      have hlt : f-x-1<N := by
        have hb := hbound x hx hxs
        omega
      obtain ⟨U,z,hUI,hUS,hz,hzV,hW⟩ := ih _ hlt V hVI hVsub hVbound g hg hgV hgf
      refine ⟨U,z,hUI,hUS,hz,?_,?_⟩
      · exact ((flip_mask hF hxlow high z hz).1 hzV).1
      · intro w hw
        rw [hW w hw, flip_mask hF hxlow high w hw]
        have hne : w ≠ f-x := fun he => hzS (he ▸ hw)
        simp [hne]

theorem erase_one {S T : Nat → Prop} {F f g : Nat}
    (hS : Frobenius S F) (hF : f≤F) (hT : MaxMissing T f)
    (hsub : Sub S T) (high : ∀ g, Special S g → F<2*g)
    (hg : Special S g) (hgt : ¬ T g) (hgf : g<f) :
    ∃ U z, MaxMissing U f ∧ Sub S U ∧ Special S z ∧ ¬ T z ∧
      ∀ w, Special S w → ((¬ U w) ↔ (¬ T w ∧ w≠z)) :=
  erase_one_aux hS hF high f T hT hsub (fun y _ _=> by omega) g hg hgt hgf

theorem filter_len_le {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ a, a∈L → p a=true → q a=true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hrest := ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    have hh := h a (List.mem_cons.mpr (Or.inl rfl))
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at * <;> omega

theorem filter_len_lt {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ a, a∈L → p a=true → q a=true)
    (hs : ∃ a, a∈L ∧ p a=false ∧ q a=true) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => simp at hs
  | cons a L ih =>
    have hrest : ∀ b, b∈L → p b=true → q b=true := fun b hb => h b (List.mem_cons.mpr (Or.inr hb))
    have hh := h a (List.mem_cons.mpr (Or.inl rfl))
    rcases hs with ⟨b,hb,hbp,hbq⟩
    rcases List.mem_cons.mp hb with he | hb
    · subst b
      have hle := filter_len_le L p q hrest
      simp [hbp,hbq]
      omega
    · have hlt := ih hrest ⟨b,hb,hbp,hbq⟩
      cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at * <;> omega

noncomputable def gapCount (T : Nat → Prop) (f : Nat) : Nat := by
  classical
  exact ((List.range f).filter (fun n => decide (¬ T n))).length

theorem max_extend {A : Nat → Prop} {f : Nat}
    (hA : Frobenius A f) :
    ∃ T, MaxMissing T f ∧ Sub A T := by
  classical
  let P := fun n => ∃ T, Frobenius T f ∧ Sub A T ∧ gapCount T f=n
  obtain ⟨n,⟨T,hT,hAT,hcount⟩,hmin⟩ := min_exists P ⟨gapCount A f,A,hA,fun _ h=>h,rfl⟩
  refine ⟨T,⟨hT,?_⟩,hAT⟩
  intro U hU hTU u hu
  by_cases hut : T u
  · exact hut
  have hulf : u<f := by
    by_cases h : f<u
    · exact False.elim (hut (hT.2.2.2 _ h))
    · by_cases he : u=f
      · exact False.elim (hU.2.2.1 (he ▸ hu))
      · omega
  have hlt : gapCount U f < gapCount T f := by
    unfold gapCount
    apply filter_len_lt
    · intro a ha hp
      have hnu : ¬ U a := of_decide_eq_true hp
      exact decide_eq_true (fun ht => hnu (hTU _ ht))
    · exact ⟨u,List.mem_range.mpr hulf,by simp [hu],by simp [hut]⟩
  exact False.elim (hmin _ (by omega) ⟨U,hU,fun a ha=> hTU a (hAT a ha),rfl⟩)

theorem singleton_mask {S : Nat → Prop} {F g : Nat}
    (hS : Frobenius S F)
    (high : ∀ w, Special S w → F<2*w)
    (hg : Special S g) :
    ∃ U, MaxMissing U g ∧ Sub S U ∧
      ∀ w, Special S w → ((¬ U w) ↔ w=g) := by
  let A : Nat → Prop := fun n => (S n ∨ (Special S n ∧ n≠g)) ∨ g<n
  have hgpos : 0<g := by
    by_cases h : g=0
    · exact False.elim (hg.1 (h.symm ▸ hS.1.1))
    · omega
  have hA : Frobenius A g := by
    refine ⟨⟨Or.inl (Or.inl hS.1.1), ?_⟩,hgpos,?_,fun n hn=>Or.inr hn⟩
    · intro a b ha hb
      rcases ha with ha|ha
      · rcases hb with hb|hb
        · rcases ha with ha|⟨ha,hag⟩
          · rcases hb with hb|⟨hb,hbg⟩
            · exact Or.inl (Or.inl (hS.1.2 ha hb))
            · by_cases h0 : a=0
              · subst a
                simpa using Or.inl (Or.inr ⟨hb,hbg⟩ : S b ∨ (Special S b ∧ b≠g))
              · have hs := special_add hb ha (by omega)
                exact Or.inl (Or.inl (Nat.add_comm b a ▸ hs))
          · rcases hb with hb|⟨hb,hbg⟩
            · by_cases h0 : b=0
              · subst b
                simpa using Or.inl (Or.inr ⟨ha,hag⟩ : S a ∨ (Special S a ∧ a≠g))
              · exact Or.inl (Or.inl (special_add ha hb (by omega)))
            · exact Or.inl (Or.inl (hS.2.2.2 _ (by have h1:=high a ha; have h2:=high b hb; omega)))
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · intro h
      rcases h with (hs|⟨_,hne⟩)|h
      · exact hg.1 hs
      · exact hne rfl
      · omega
  obtain ⟨U,hU,hAU⟩ := max_extend hA
  refine ⟨U,hU,fun n hn => hAU _ (Or.inl (Or.inl hn)),?_⟩
  intro w hw
  constructor
  · intro hn
    by_cases he : w=g
    · exact he
    · exact False.elim (hn (hAU _ (Or.inl (Or.inr ⟨hw,he⟩))))
  · intro he
    subst w
    exact hU.1.2.2.1

end HighGap
