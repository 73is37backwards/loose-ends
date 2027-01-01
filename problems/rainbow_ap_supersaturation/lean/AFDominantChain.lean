module
public import problems.rainbow_ap_supersaturation.lean.AFDominantBasic
@[expose] public section

namespace RainbowAmplification.AF
open Finset

private theorem both_gap_parities {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hB : HasGapTwo c l u B) (hC : HasGapTwo c l u C) :
    ∃ p : ℤ, (∀ x∈colPts c l u B, x%2=p) ∧ (∀ x∈colPts c l u C, x%2=1-p) := by
  obtain ⟨i,hi,hi',hBi,hBi'⟩ := hB
  obtain ⟨j,hj,hj',hCj,hCj'⟩ := hC
  have hc (x : ℤ) (hx : x∈colPts c l u C) : x%2=1-i%2 := by
    have H := gap_two_parity h hr hNA hi hi' hBi hBi' hx
    omega
  have hp := hc j (mem_colPts.mpr ⟨hj,by omega,hCj⟩)
  refine ⟨i%2,?_,hc⟩
  intro x hx
  have H := gap_two_parity (triple_swap A B C h) hr hNA hj hj' hCj hCj' hx
  omega

private theorem same_color_parity {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) {p : ℤ}
    (hB : ∀ x∈colPts c l u B, x%2=p) (hC : ∀ x∈colPts c l u C, x%2=1-p)
    {x y : ℤ} (hx : x∈Icc l u) (hy : y∈Icc l u) (hne : c x≠A) (he : c x=c y) :
    x%2=y%2 := by
  obtain ⟨hxl,hxu⟩ := mem_Icc.mp hx
  obtain ⟨hyl,hyu⟩ := mem_Icc.mp hy
  rcases three_colors A B C (c x) h with hA|hBC|hBC
  · exact (hne hA).elim
  · rw [hB x (mem_colPts.mpr ⟨hxl,hxu,hBC⟩),
      hB y (mem_colPts.mpr ⟨hyl,hyu,he.symm.trans hBC⟩)]
  · rw [hC x (mem_colPts.mpr ⟨hxl,hxu,hBC⟩),
      hC y (mem_colPts.mpr ⟨hyl,hyu,he.symm.trans hBC⟩)]

private theorem ordered_chain_small {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hBg : HasGapTwo c l u B)
    (hCg : HasGapTwo c l u C) {P d i0 : ℤ}
    (hB : ∀ x∈colPts c l u B, x%2=P) (hC : ∀ x∈colPts c l u C, x%2=1-P)
    (hd : 3≤ d) (hmin : ∀ x∈colPts c l u B, ∀ y∈colPts c l u C, d≤|y-x|)
    (h0 : i0∈colPts c l u B) (h1 : i0+d∈colPts c l u C) (hleft : i0-d< l) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤ u-l+5 := by
  obtain ⟨hil,hiu,hiB⟩ := mem_colPts.mp h0
  obtain ⟨h1l,h1u,hiC⟩ := mem_colPts.mp h1
  have hdo : d%2=1 := by
    have Hb := hB i0 h0
    have Hc := hC (i0+d) h1
    omega
  let pos : ℕ→ℤ := fun j => i0+(j:ℤ)*d
  have pos0 : pos 0=i0 := by simp [pos]
  have pos1 : pos 1=i0+d := by simp [pos]
  have pos_succ (j : ℕ) : pos (j+1)=pos j+d := by dsimp [pos]; ring
  have pos_mono : Monotone pos := by
    intro j k hj
    dsimp [pos]
    have H : (j:ℤ)≤(k:ℤ) := by exact_mod_cast hj
    have H' := mul_le_mul_of_nonneg_right H (show 0≤d by omega)
    omega
  have poss : ∃ j : ℕ, u< pos j := by
    refine ⟨(u-i0+1).toNat,?_⟩
    have H : ((u-i0+1).toNat:ℤ)=u-i0+1 := Int.toNat_of_nonneg (by omega)
    dsimp [pos]
    rw [H]
    nlinarith
  let q := Nat.find poss
  have hq : u< pos q := Nat.find_spec poss
  have hq2 : 2≤ q := by
    by_contra hn
    have hh : q=0 ∨ q=1 := by omega
    rcases hh with hh|hh
    · rw [hh,pos0] at hq; omega
    · rw [hh,pos1] at hq; omega
  let p := q-1
  have hp : 1≤ p := by dsimp [p]; omega
  have hqp : q=p+1 := by dsimp [p]; omega
  have pos_mem (j : ℕ) (hj : j≤ p) : pos j∈Icc l u := by
    have H := pos_mono (Nat.zero_le j)
    rw [pos0] at H
    exact mem_Icc.mpr ⟨by omega,le_of_not_gt (Nat.find_min poss (by change j< q; omega))⟩
  have hup : u< pos p+d := by rwa [hqp,pos_succ] at hq
  have pair (j : ℕ) (hj : j+1≤ p) :
      c (pos j)≠A ∧ c (pos (j+1))≠A ∧ c (pos j)≠c (pos (j+1)) := by
    induction j with
    | zero =>
      rw [pos0,pos1,hiB,hiC]
      exact ⟨h.1.symm,h.2.1.symm,h.2.2⟩
    | succ j ih =>
      have H := ih (by omega)
      have hR := rf_last hr (x:=pos j) (y:=pos (j+1)) (z:=pos (j+1+1))
        (pos_mem j (by omega)) (pos_mem (j+1) (by omega)) (pos_mem (j+1+1) (by omega))
        (by rw [pos_succ (j+1),pos_succ j]; ring) H.2.2
      have hnew : c (pos (j+1+1))≠A :=
        hR.elim (fun h0=> h0.trans_ne H.1) (fun h0=> h0.trans_ne H.2.1)
      refine ⟨H.2.1,hnew,?_⟩
      intro he
      have hh := same_color_parity h hB hC (pos_mem (j+1) (by omega))
        (pos_mem (j+1+1) (by omega)) H.2.1 he
      rw [pos_succ (j+1)] at hh
      omega
  have nonA (j : ℕ) (hj : j≤ p) : c (pos j)≠A := by
    by_cases hlt : j< p
    · exact (pair j (by omega)).1
    · have he : j=p := by omega
      rw [he,show p=p-1+1 by omega]
      exact (pair (p-1) (by omega)).2.1
  have pair_col (j : ℕ) (hj : j+1≤ p) :
      (c (pos j)=B ∧ c (pos (j+1))=C) ∨ (c (pos j)=C ∧ c (pos (j+1))=B) := by
    have H := pair j hj
    rcases three_colors A B C (c (pos j)) h with hA|hBB|hCC
    · exact (H.1 hA).elim
    · rcases three_colors A B C (c (pos (j+1))) h with hA'|hB'|hC'
      · exact (H.2.1 hA').elim
      · exact (H.2.2 (hBB.trans hB'.symm)).elim
      · exact Or.inl ⟨hBB,hC'⟩
    · rcases three_colors A B C (c (pos (j+1))) h with hA'|hB'|hC'
      · exact (H.2.1 hA').elim
      · exact Or.inr ⟨hCC,hB'⟩
      · exact (H.2.2 (hCC.trans hC'.symm)).elim
  have middle (j : ℕ) (hj : j+1≤ p) (z : ℤ) (hz1 : pos j< z) (hz2 : z< pos (j+1)) :
      c z=A := by
    obtain ⟨hjl,hju⟩ := mem_Icc.mp (pos_mem j (by omega))
    obtain ⟨hkl,hku⟩ := mem_Icc.mp (pos_mem (j+1) (by omega))
    have step := pos_succ j
    rcases three_colors A B C (c z) h with hz|hz|hz
    · exact hz
    · rcases pair_col j hj with hBC|hCB
      · have hh := hmin z (mem_colPts.mpr ⟨by omega,by omega,hz⟩)
          (pos (j+1)) (mem_colPts.mpr ⟨hkl,hku,hBC.2⟩)
        rw [abs_of_pos (sub_pos.mpr hz2)] at hh
        omega
      · have hh := hmin z (mem_colPts.mpr ⟨by omega,by omega,hz⟩)
          (pos j) (mem_colPts.mpr ⟨hjl,hju,hCB.1⟩)
        rw [abs_of_neg (sub_neg.mpr hz1)] at hh
        omega
    · rcases pair_col j hj with hBC|hCB
      · have hh := hmin (pos j) (mem_colPts.mpr ⟨hjl,hju,hBC.1⟩)
          z (mem_colPts.mpr ⟨by omega,by omega,hz⟩)
        rw [abs_of_pos (sub_pos.mpr hz1)] at hh
        omega
      · have hh := hmin (pos (j+1)) (mem_colPts.mpr ⟨hkl,hku,hCB.2⟩)
          z (mem_colPts.mpr ⟨by omega,by omega,hz⟩)
        rw [abs_of_neg (sub_neg.mpr hz2)] at hh
        omega
  have on_chain (z : ℤ) (hz1 : i0≤ z) (hz2 : z≤ pos p) (hz : c z≠A) :
      ∃ j≤ p, z=pos j := by
    have H : ∃ j : ℕ, z≤ pos j := ⟨p,hz2⟩
    let j := Nat.find H
    have hJ : j≤ p := Nat.find_min' H hz2
    have hZj : z≤ pos j := Nat.find_spec H
    by_cases he : z=pos j
    · exact ⟨j,hJ,he⟩
    · have hj0 : 0< j := by
        by_contra hn
        have hh : j=0 := by omega
        rw [hh,pos0] at hZj he
        omega
      have hlt : pos (j-1)< z := lt_of_not_ge (Nat.find_min H (by change j-1< j; omega))
      have he' : j-1+1=j := by omega
      exact (hz (middle (j-1) (by omega) z hlt (by rw [he']; omega))).elim
  have ends_left (z : ℤ) (hzl : l≤ z) (hzi : z≤ i0) (hz : c z≠A) : c z=B := by
    rcases three_colors A B C (c z) h with hA|hBB|hCC
    · exact (hz hA).elim
    · exact hBB
    · have H := hmin i0 h0 z (mem_colPts.mpr ⟨hzl,by omega,hCC⟩)
      rw [abs_of_nonpos (by omega : z-i0≤0)] at H
      omega
  have end_mem := mem_Icc.mp (pos_mem p le_rfl)
  have end_color : c (pos p)=B ∨ c (pos p)=C := by
    rcases three_colors A B C (c (pos p)) h with hA|hB'|hC'
    · exact (nonA p le_rfl hA).elim
    · exact Or.inl hB'
    · exact Or.inr hC'
  have ends_right (z : ℤ) (hz1 : pos p≤ z) (hz2 : z≤ u) (hz : c z≠A) :
      c z=c (pos p) := by
    rcases three_colors A B C (c z) h with hA|hBB|hCC
    · exact (hz hA).elim
    · rcases end_color with hEB|hEC
      · exact hBB.trans hEB.symm
      · have H := hmin z (mem_colPts.mpr ⟨by omega,hz2,hBB⟩)
          (pos p) (mem_colPts.mpr ⟨end_mem.1,end_mem.2,hEC⟩)
        rw [abs_of_nonpos (by omega : pos p-z≤0)] at H
        omega
    · rcases end_color with hEB|hEC
      · have H := hmin (pos p) (mem_colPts.mpr ⟨end_mem.1,end_mem.2,hEB⟩)
          z (mem_colPts.mpr ⟨by omega,hz2,hCC⟩)
        rw [abs_of_nonneg (by omega : 0≤ z-pos p)] at H
        omega
      · exact hCC.trans hEC.symm
  have gap_in_tail (i : ℤ) (hi : c i≠A) (hi' : c (i+2)≠A) :
      i+2≤ i0 ∨ pos p≤ i := by
    by_contra hn
    push Not at hn
    obtain ⟨hlo,hhi⟩ := hn
    by_cases hle : i≤ i0
    · have hh := middle 0 (by omega) (i+2) (by rw [pos0]; omega)
        (by rw [pos1]; omega)
      exact hi' hh
    · by_cases hge : pos p≤ i+2
      · have step := pos_succ (p-1)
        rw [show p-1+1=p by omega] at step
        exact hi (middle (p-1) (by omega) i (by omega) (by rw [show p-1+1=p by omega]; omega))
      · obtain ⟨j,hj,he⟩ := on_chain i (by omega) (by omega) hi
        obtain ⟨k,hk,hf⟩ := on_chain (i+2) (by omega) (by omega) hi'
        have hjk : j< k := by
          by_contra H
          have HH := pos_mono (by omega : k≤ j)
          omega
        have H := pos_mono (by omega : j+1≤ k)
        rw [pos_succ j] at H
        omega
  obtain ⟨a,hal,haU,ha,ha'⟩ := hBg
  obtain ⟨b,hbl,hbU,hb,hb'⟩ := hCg
  have hbtail := gap_in_tail b (hb.trans_ne h.2.1.symm) (hb'.trans_ne h.2.1.symm)
  have hright : c (pos p)=C := by
    rcases hbtail with hL|hR
    · exact (h.2.2 ((ends_left b hbl (by omega) (hb.trans_ne h.2.1.symm)).symm.trans hb)).elim
    · exact (ends_right b hR (by omega) (hb.trans_ne h.2.1.symm)).symm.trans hb
  have hatail := gap_in_tail a (ha.trans_ne h.1.symm) (ha'.trans_ne h.1.symm)
  have ha0 : a< i0 := by
    rcases hatail with hL|hR
    · omega
    · exact (h.2.2 (ha.symm.trans ((ends_right a hR (by omega) (ha.trans_ne h.1.symm)).trans hright))).elim
  have hp1 : p=1 := by
    by_contra hn
    have hp2 : 2≤ p := by omega
    have h2B : c (pos 2)=B := by
      have H := pair_col 1 (by omega)
      rw [pos1,hiC] at H
      exact H.elim (fun hh=>(h.2.2 hh.1.symm).elim) And.right
    have hp3 : 3≤ p := by
      by_contra h3
      have hEq : p=2 := by omega
      rw [hEq] at hright
      exact h.2.2 (h2B.symm.trans hright)
    have h2pos : pos 2=i0+2*d := by simp [pos]
    have h3pos : pos 3=i0+3*d := by simp [pos]
    let z := i0+2*d+(i0-a)
    have hzA : c z=A := middle 2 hp3 z (by rw [h2pos]; dsimp [z]; omega)
      (by rw [h3pos]; dsimp [z]; omega)
    have hzI : z∈Icc l u := by
      obtain ⟨h2l,h2u⟩ := mem_Icc.mp (pos_mem 2 (by omega))
      obtain ⟨h3l,h3u⟩ := mem_Icc.mp (pos_mem 3 hp3)
      rw [h2pos] at h2l
      rw [h3pos] at h3u
      exact mem_Icc.mpr ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩
    have H := rf_last hr (x:=a) (y:=i0+d) (z:=z)
      (mem_Icc.mpr ⟨hal,by omega⟩) (mem_Icc.mpr ⟨h1l,h1u⟩) hzI
      (by dsimp [z]; ring) (by rw [ha,hiC]; exact h.2.2)
    rw [ha,hiC,hzA] at H
    exact H.elim h.1 h.2.1
  have hePos : pos p=i0+d := by rw [hp1,pos1]
  have allB (z : ℤ) (hz : z∈colPts c l u B) : z≤ i0 := by
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hz
    by_contra hn
    by_cases hz' : z< pos p
    · have hh := middle 0 (by omega) z (by rw [pos0]; omega) (by rw [pos1]; omega)
      exact h.1 (hh.symm.trans h3)
    · exact h.2.2 (h3.symm.trans ((ends_right z (by omega) h2 (h3.trans_ne h.1.symm)).trans hright))
  have allC (z : ℤ) (hz : z∈colPts c l u C) : pos p≤ z := by
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hz
    by_contra hn
    by_cases hz' : z≤ i0
    · exact h.2.2 ((ends_left z h1 hz' (h3.trans_ne h.2.1.symm)).symm.trans h3)
    · have hh := middle 0 (by omega) z (by rw [pos0]; omega) (by rw [pos1]; omega)
      exact h.2.1 (hh.symm.trans h3)
  have HB := spaced_card_interval (colPts c l u B) 2 l i0 (by omega) (by omega)
    (fun z hz=>(mem_colPts.mp hz).1) allB (fun x hx y hy hxy=> by
      have H1 := hB x hx
      have H2 := hB y hy
      omega)
  have HC := spaced_card_interval (colPts c l u C) 2 (pos p) u (by omega) (by omega)
    allC (fun z hz=>(mem_colPts.mp hz).2.1) (fun x hx y hy hxy=> by
      have H1 := hC x hx
      have H2 := hC y hy
      omega)
  rw [hePos] at HC hup
  by_cases hh : 6*((colPts c l u B).card:ℤ)≤ u-l+5
  · exact ⟨B,hh⟩
  · exact ⟨C,by omega⟩

/-- The two gap-two patterns force opposite parities and one isolated
cross-color interval, giving the finite density threshold. -/
theorem both_gaps_small {c : ℤ→Color} {l u : ℤ} {A B C : Color}
    (h : Triple A B C) (hr : RF c l u) (hNA : NoAdjOther c l u A)
    (hno : ¬ HasPair c l u B C) (hBg : HasGapTwo c l u B) (hCg : HasGapTwo c l u C) :
    ∃ D : Color, 6*((colPts c l u D).card:ℤ)≤ u-l+5 := by
  classical
  obtain ⟨P,hB,hC⟩ := both_gap_parities h hr hNA hBg hCg
  let S := (colPts c l u B) ×ˢ (colPts c l u C)
  have hS : S.Nonempty := by
    obtain ⟨a,ha,ha',h1,_⟩ := hBg
    obtain ⟨b,hb,hb',h2,_⟩ := hCg
    exact ⟨(a,b),mem_product.mpr ⟨mem_colPts.mpr ⟨ha,by omega,h1⟩,
      mem_colPts.mpr ⟨hb,by omega,h2⟩⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (fun z : ℤ×ℤ => |z.2-z.1|) hS
  let d := |z.2-z.1|
  obtain ⟨hz1,hz2⟩ := mem_product.mp hz
  have hd : 3≤ d := cross_gap hr h.2.2 hno hz1 hz2
  have hmin' : ∀ x∈colPts c l u B, ∀ y∈colPts c l u C, d≤|y-x| :=
    fun x hx y hy => hmin (x,y) (mem_product.mpr ⟨hx,hy⟩)
  let T := (Icc l (u-d)).filter (fun x => (c x=B ∧ c (x+d)=C) ∨ (c x=C ∧ c (x+d)=B))
  have hT : T.Nonempty := by
    obtain ⟨h1,h2,h3⟩ := mem_colPts.mp hz1
    obtain ⟨h4,h5,h6⟩ := mem_colPts.mp hz2
    by_cases hh : z.1≤ z.2
    · have he : d=z.2-z.1 := abs_of_nonneg (by omega)
      exact ⟨z.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,
        Or.inl ⟨h3,by rwa [show z.1+d=z.2 by omega]⟩⟩⟩
    · have he : d=z.1-z.2 := by dsimp [d]; rw [abs_of_neg (by omega : z.2-z.1<0)]; ring
      exact ⟨z.2,mem_filter.mpr ⟨mem_Icc.mpr ⟨h4,by omega⟩,
        Or.inr ⟨h6,by rwa [show z.2+d=z.1 by omega]⟩⟩⟩
  let i := T.min' hT
  have hi := T.min'_mem hT
  obtain ⟨hiI,hiC⟩ := mem_filter.mp hi
  obtain ⟨hil,hiu⟩ := mem_Icc.mp hiI
  have left : i-d< l := by
    by_contra hn
    push Not at hn
    have H := rf_last hr (x:=i+d) (y:=i) (z:=i-d)
      (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨hil,by omega⟩)
      (mem_Icc.mpr ⟨hn,by omega⟩) (by ring)
      (by rcases hiC with hh|hh
          · rw [hh.2,hh.1]; exact h.2.2.symm
          · rw [hh.2,hh.1]; exact h.2.2)
    have hdodd : d%2=1 := by
      rcases hiC with hh|hh
      · have H1 := hB i (mem_colPts.mpr ⟨hil,by omega,hh.1⟩)
        have H2 := hC (i+d) (mem_colPts.mpr ⟨by omega,by omega,hh.2⟩)
        omega
      · have H1 := hC i (mem_colPts.mpr ⟨hil,by omega,hh.1⟩)
        have H2 := hB (i+d) (mem_colPts.mpr ⟨by omega,by omega,hh.2⟩)
        omega
    have hne : c (i-d)≠c i := by
      intro he
      have hNA' : c i≠A := by
        rcases hiC with hh|hh
        · exact hh.1.trans_ne h.1.symm
        · exact hh.1.trans_ne h.2.1.symm
      have H := same_color_parity h hB hC (mem_Icc.mpr ⟨hil,by omega⟩)
        (mem_Icc.mpr ⟨hn,by omega⟩) hNA' he.symm
      omega
    have hEq := H.resolve_right hne
    have hm : i-d∈T := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hn,by omega⟩,?_⟩
      rw [sub_add_cancel,hEq]
      exact hiC.elim (fun h=> Or.inr ⟨h.2,h.1⟩) (fun h=> Or.inl ⟨h.2,h.1⟩)
    have hh := T.min'_le (i-d) hm
    change i≤ i-d at hh
    omega
  rcases hiC with hiC|hiC
  · exact ordered_chain_small h hr hBg hCg hB hC hd hmin'
      (mem_colPts.mpr ⟨hil,by omega,hiC.1⟩)
      (mem_colPts.mpr ⟨by omega,by omega,hiC.2⟩) left
  · apply ordered_chain_small (triple_swap A B C h) hr hCg hBg (P:=1-P) hC
      (fun x hx=> by have H:=hB x hx; omega) hd
      (fun x hx y hy=> by rw [abs_sub_comm]; exact hmin' y hy x hx)
      (mem_colPts.mpr ⟨hil,by omega,hiC.1⟩)
      (mem_colPts.mpr ⟨by omega,by omega,hiC.2⟩) left

end RainbowAmplification.AF
