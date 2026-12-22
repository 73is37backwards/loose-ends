module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import problems.serradilla_merinero_gap_swaps.lean.Orbit

@[expose] public section
namespace SwapOrbit

open Finset

def Low (G : Finset Nat) (D : Nat) := (Finset.Icc 1 D) \ G

def Large (G A : Finset Nat) (D : Nat) := (G \ A).filter (fun n => D<n)

def Top (G A : Finset Nat) (k : Nat) : Prop :=
  A ⊆ G ∧ A.card=k-1 ∧ ∀ a∈A, ∀ b∈G, b∉A → b<a

theorem top_exists (G : Finset Nat) (k : Nat) (hk : 1≤k) (hkG : k≤G.card) :
    ∃ A : Finset Nat, Top G A k := by
  classical
  let D := G.card-k+1
  let e := G.orderEmbOfFin rfl
  let E : Fin (k-1) ↪ Nat := ⟨fun i=>e ⟨D+i.val,by dsimp [D]; omega⟩,by
    intro i j he
    have hh := e.injective he
    apply Fin.ext
    have hhv := congrArg Fin.val hh
    change D+i.val=D+j.val at hhv
    omega⟩
  let A := (Finset.univ : Finset (Fin (k-1))).map E
  refine ⟨A,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ha
    rw [←hi]
    exact G.orderEmbOfFin_mem rfl _
  · simp [A]
  · intro a ha b hb hbA
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ha
    have hb' : b∈Set.range e := by simpa [e] using hb
    obtain ⟨j,hj⟩ := hb'
    have hlt : j.val<D := by
      by_contra hn
      have hle : D≤j.val := by omega
      let t : Fin (k-1) := ⟨j.val-D,by dsimp [D] at *; omega⟩
      apply hbA
      apply Finset.mem_map.mpr
      refine ⟨t,Finset.mem_univ _,?_⟩
      have ht : (⟨D+t.val,by dsimp [D]; omega⟩ : Fin G.card)=j := by
        apply Fin.ext
        dsimp [t]
        omega
      change e ⟨D+t.val,_⟩=b
      rwa [ht]
    rw [←hi,←hj]
    exact e.strictMono (show j < ⟨D+i.val,by dsimp [D]; omega⟩ by change j.val<D+i.val; omega)

theorem data_exists (G A : Finset Nat) (k : Nat)
    (hmon : AddMon (fun n => n∉G)) (hk : 1≤k) (hkG : k≤G.card)
    (hdom : ∃ n, 0<n ∧ n≤G.card-k+1 ∧ n∉G) (htop : Top G A k) :
    let D := G.card-k+1
    ∃ r : Nat, ∃ p q : Nat → Nat,
      r=(Low G D).card ∧ 0<r ∧ Data (fun n=>n∉G) (fun n=>n∈A) p q r D ∧
      (∀ n, n∈Low G D ↔ ∃ i, 0<i ∧ i≤r ∧ p i=n) ∧
      (∀ n, n∈Large G A D ↔ ∃ i, 0<i ∧ i≤r ∧ q i=n) ∧
      (∀ a∈A, ∀ i, 0<i → i≤r → q i<a) := by
  classical
  let D := G.card-k+1
  let L := Low G D
  let H := Large G A D
  let r := L.card
  let K := G \ A
  have hK : K.card=D := by
    rw [Finset.card_sdiff_of_subset htop.1]
    have hc := htop.2.1
    dsimp [D]
    omega
  have hAabove : ∀ a∈A, D<a := by
    intro a ha
    have hsub : K⊆Finset.Icc 1 (a-1) := by
      intro b hb
      obtain ⟨hbG,hbA⟩ := Finset.mem_sdiff.mp hb
      have hbpos : 0<b := by
        by_contra hh
        have he : b=0 := by omega
        exact hmon.1 (he ▸ hbG)
      have hba := htop.2.2 a ha b hbG hbA
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hc := Finset.card_le_card hsub
    rw [hK,Nat.card_Icc] at hc
    omega
  have hKlow : K ∩ Finset.Icc 1 D = G ∩ Finset.Icc 1 D := by
    ext n
    simp only [Finset.mem_inter,Finset.mem_Icc]
    constructor
    · intro ⟨hn,hh⟩
      exact ⟨(Finset.mem_sdiff.mp hn).1,hh⟩
    · intro ⟨hn,hh⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨hn,fun ha=>by have hab:=hAabove n ha; omega⟩,hh⟩
  have hKL : K \ Finset.Icc 1 D = H := by
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc, K,H, Large, Finset.mem_filter]
    constructor
    · intro ⟨⟨hn,ha⟩,hh⟩
      have hnpos : 0<n := by
        by_contra h0
        have he : n=0 := by omega
        exact hmon.1 (he ▸ hn)
      exact ⟨⟨hn,ha⟩,by omega⟩
    · intro ⟨⟨hn,ha⟩,hh⟩
      exact ⟨⟨hn,ha⟩,by omega⟩
  have hpartsK : (K ∩ Finset.Icc 1 D).card + H.card = D := by
    have hh := Finset.card_sdiff_add_card_eq_card (s:=K ∩ Finset.Icc 1 D) (t:=K) (Finset.inter_subset_left)
    have he : K \ (K ∩ Finset.Icc 1 D)=H := by
      rw [←hKL]
      ext n
      simp
    rw [he,hK] at hh
    omega
  have hpartsL : (G ∩ Finset.Icc 1 D).card + L.card = D := by
    have hh := Finset.card_sdiff_add_card_eq_card (s:=G ∩ Finset.Icc 1 D) (t:=Finset.Icc 1 D) (Finset.inter_subset_right)
    have he : Finset.Icc 1 D \ (G ∩ Finset.Icc 1 D)=L := by
      ext n
      simp [L,Low]
    rw [he,Nat.card_Icc] at hh
    omega
  have hH : H.card=r := by
    rw [hKlow] at hpartsK
    dsimp [r]
    omega
  have hr : 0<r := by
    obtain ⟨n,hn,hnD,hnG⟩ := hdom
    apply Finset.card_pos.mpr
    exact ⟨n,Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hnD⟩,hnG⟩⟩
  let eL := L.orderEmbOfFin (show L.card=r from rfl)
  let eH := H.orderEmbOfFin hH
  let p n := if h : 0<n ∧ n≤r then eL ⟨n-1,by omega⟩ else 0
  let q n := if h : 0<n ∧ n≤r then eH ⟨r-n,by omega⟩ else 0
  have hpval : ∀ i (hi:0<i) (hir:i≤r), p i=eL ⟨i-1,by omega⟩ := by
    intro i hi hir
    simp [p,hi,hir]
  have hqval : ∀ i (hi:0<i) (hir:i≤r), q i=eH ⟨r-i,by omega⟩ := by
    intro i hi hir
    simp [q,hi,hir]
  have hpL : ∀ i,0<i → i≤r → p i∈L := by
    intro i hi hir
    rw [hpval i hi hir]
    exact L.orderEmbOfFin_mem rfl _
  have hqH : ∀ i,0<i → i≤r → q i∈H := by
    intro i hi hir
    rw [hqval i hi hir]
    exact H.orderEmbOfFin_mem hH _
  have hpComplete : ∀ n,n∈L ↔ ∃ i,0<i ∧ i≤r ∧ p i=n := by
    intro n
    constructor
    · intro hn
      have hn' : n∈Set.range eL := by simpa [eL] using hn
      obtain ⟨j,hj⟩ := hn'
      refine ⟨j.val+1,by omega,by omega,?_⟩
      rw [hpval _ (by omega) (by omega)]
      simpa using hj
    · rintro ⟨i,hi,hir,he⟩
      exact he ▸ hpL i hi hir
  have hqComplete : ∀ n,n∈H ↔ ∃ i,0<i ∧ i≤r ∧ q i=n := by
    intro n
    constructor
    · intro hn
      have hn' : n∈Set.range eH := by simpa [eH] using hn
      obtain ⟨j,hj⟩ := hn'
      refine ⟨r-j.val,by omega,by omega,?_⟩
      rw [hqval _ (by omega) (by omega)]
      have he : (⟨r-(r-j.val),by omega⟩ : Fin r)=j := by apply Fin.ext; simp; omega
      rwa [he]
    · rintro ⟨i,hi,hir,he⟩
      exact he ▸ hqH i hi hir
  have hp0 : p 0=0 := by simp [p]
  have hpstrict : ∀ i j, i<j → j≤r → p i<p j := by
    intro i j hij hjr
    by_cases h0 : i=0
    · subst i; rw [hp0]
      have hpj := Finset.mem_sdiff.mp (hpL j (by omega) hjr)
      have hh := Finset.mem_Icc.mp hpj.1
      omega
    · rw [hpval i (by omega) (by omega),hpval j (by omega) hjr]
      exact eL.strictMono (show (⟨i-1,by omega⟩ : Fin r)<⟨j-1,by omega⟩ by change i-1<j-1; omega)
  have hqstrict : ∀ i j, 0<i → i<j → j≤r → q j<q i := by
    intro i j hi hij hjr
    rw [hqval i hi (by omega),hqval j (by omega) hjr]
    exact eH.strictMono (show (⟨r-j,by omega⟩ : Fin r)<⟨r-i,by omega⟩ by change r-j<r-i; omega)
  refine ⟨r,p,q,rfl,hr,?_,hpComplete,hqComplete,?_⟩
  · constructor
    · exact hmon
    · exact hp0
    · intro i hi; exact hpstrict i (i+1) (by omega) (by omega)
    · intro i hi; exact (Finset.mem_sdiff.mp (hpL (i+1) (by omega) (by omega))).2
    · intro i hi hir
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hpL i hi hir)).1).2
    · intro i n hi hpin hnp hng
      have hpD := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hpL (i+1) (by omega) (by omega))).1).2
      have hnL : n∈L := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hng⟩
      obtain ⟨j,hj,hjr,he⟩ := (hpComplete n).1 hnL
      by_cases hjle : j≤i
      · have hh : p j ≤ p i := by
          by_cases hje : j=i
          · simp [hje]
          · exact Nat.le_of_lt (hpstrict j i (by omega) (by omega))
        omega
      · have hh : p (i+1)≤p j := by
          by_cases hje : j=i+1
          · simp [hje]
          · exact Nat.le_of_lt (hpstrict (i+1) j (by omega) hjr)
        omega
    · intro i hi hir; exact (Finset.mem_filter.mp (hqH i hi hir)).2
    · intro i hi hir hnot; exact hnot ((Finset.mem_sdiff.mp (Finset.mem_filter.mp (hqH i hi hir)).1).1)
    · exact hqstrict
    · intro n hn hnot; exact hnot (htop.1 hn)
    · intro n i hn hi hir he
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hqH i hi hir)).1).2 (he ▸ hn)
    · intro i n hi hir hqn hnA
      by_cases hnG : n∈G
      · have hqD := (Finset.mem_filter.mp (hqH i hi hir)).2
        have hnH : n∈H := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnG,hnA⟩,by omega⟩
        obtain ⟨j,hj,hjr,he⟩ := (hqComplete n).1 hnH
        have hji : j<i := by
          by_contra hnot
          by_cases hje : j=i
          · subst j; omega
          · have hh := hqstrict i j hi (by omega) hjr
            omega
        exact Or.inr ⟨j,hj,hji,he⟩
      · exact Or.inl hnG
  · intro a ha i hi hir
    have hh := Finset.mem_sdiff.mp (Finset.mem_filter.mp (hqH i hi hir)).1
    exact htop.2.2 a ha _ hh.1 hh.2

end SwapOrbit
