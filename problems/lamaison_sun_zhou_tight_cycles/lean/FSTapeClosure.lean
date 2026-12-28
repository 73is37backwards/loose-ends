module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLongKernel
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLinearClosure
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset
variable {b n k : ℕ} {hk : 3≤k} {hn : k+2≤n} {rev : Bool}
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {w : C→ℝ} {T K : Finset (Tuple k C)}
variable {S G tiny : Finset ℕ} {j u : ℕ}

theorem fsWindow_get (W : List (ℕ×ℕ)) (s L a : ℕ) (ha : a<L) :
    (fsWindow W s L)[a]'(by simpa using ha)=fsPair W (s+a) := by
  simp [fsWindow]

/-- Every subinterval of a cyclic window has the expected starting position. -/
theorem fsWindow_subinterval (W : List (ℕ×ℕ)) (i len : ℕ) (A D B : List (ℕ×ℕ))
    (h : fsWindow W i len=A++D++B) :
    D=fsWindow W (i+A.length) D.length := by
  have hlen : len=A.length+D.length+B.length := by
    simpa only [fsWindow_length,List.length_append] using congrArg List.length h
  have H : fsWindow W i A.length ++ fsWindow W (i+A.length) D.length ++
      fsWindow W (i+A.length+D.length) B.length=A++D++B := by
    rw [←fsWindow_append,Nat.add_assoc i A.length D.length,←fsWindow_append,←hlen,h]
  have H' := congrArg (fun l : List (ℕ×ℕ)=>(l.drop A.length).take D.length) H
  symm
  change ((fsWindow W i A.length ++ fsWindow W (i+A.length) D.length ++
      fsWindow W (i+A.length+D.length) B.length).drop A.length).take D.length =
    ((A++D++B).drop A.length).take D.length at H'
  rw [List.append_assoc,List.drop_left' (fsWindow_length W i A.length),
    List.take_left' (fsWindow_length W (i+A.length) D.length),
    List.append_assoc,List.drop_left,List.take_left] at H'
  exact H'

theorem fsWindow_allDiag {W : List (ℕ×ℕ)} {i L : ℕ}
    (h : fsAllDiagonal (fsWindow W i L)) : ∀ a<L,fsDiagonal W (i+a) := by
  intro a ha
  have H : fsPair W (i+a)∈fsWindow W i L :=
    List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩
  exact h _ H

theorem fsIsolated_of_mod {W : List (ℕ×ℕ)} {L i : ℕ} (hL : L≤W.length)
    (h : fsIsolated W L (i%W.length)) : fsIsolated W L i := by
  intro t ht ht'
  obtain ⟨H1,H2⟩ := h t ht ht'
  unfold fsDiagonal at *
  rw [fsPair_period] at H1
  have e1 : i%W.length+W.length-t=i%W.length+(W.length-t) := by omega
  have e2 : i+W.length-t=i+(W.length-t) := by omega
  rw [e1,fsPair_period] at H2
  rw [e2]
  exact ⟨H1,H2⟩

theorem fsPair_add_length (W : List (ℕ×ℕ)) (i : ℕ) :
    fsPair W (i+W.length)=fsPair W i := by unfold fsPair; rw [Nat.add_mod_right]

theorem fsGoodTape_at {W : List (ℕ×ℕ)} {L : ℕ} (hL : L≤W.length) (hpos : 0<W.length)
    (hgood : fsGoodTape k L S G tiny j u W) (i : ℕ)
    (hneq : (fsPair W i).1≠(fsPair W i).2) :
    ((fsPair W i).1∉S ∧ (fsPair W i).2∉S) ∨ (fsIsolated W L i ∧
      (fsPair W i=(k,j) ∨ fsPair W i=(1,u) ∨
        ((fsPair W i).1∈G ∧ (fsPair W i).2∉tiny) ∨ ((fsPair W i).2∈G ∧ (fsPair W i).1∉tiny))) := by
  have H : fsPair W (i%W.length)=fsPair W i := by
    simpa only [Nat.add_zero] using fsPair_period W i 0
  have hh := hgood.2 (i%W.length) (Nat.mod_lt _ hpos)
  change _ → _ ∨ (fsIsolated W L (i%W.length) ∧ _) at hh
  rw [H] at hh
  rcases hh hneq with Hs|⟨Hi,Hr⟩
  · exact Or.inl Hs
  · exact Or.inr ⟨fsIsolated_of_mod hL Hi,Hr⟩

/-- Two unequal arrows within L positions must both be safe: an exceptional
arrow has L intervening diagonals on each side. -/
theorem fsNear_safe {W : List (ℕ×ℕ)} {L : ℕ} (hL : L≤W.length) (hpos : 0<W.length)
    (hgood : fsGoodTape k L S G tiny j u W) (i d : ℕ) (hd : 1≤d) (hdL : d≤L)
    (hp : (fsPair W i).1≠(fsPair W i).2)
    (hq : (fsPair W (i+d)).1≠(fsPair W (i+d)).2) :
    ((fsPair W i).1∉S ∧ (fsPair W i).2∉S) ∧
      ((fsPair W (i+d)).1∉S ∧ (fsPair W (i+d)).2∉S) := by
  constructor
  · rcases fsGoodTape_at hL hpos hgood i hp with H|⟨Hi,_⟩
    · exact H
    · exact (hq (Hi d hd hdL).1).elim
  · rcases fsGoodTape_at hL hpos hgood (i+d) hq with H|⟨Hi,_⟩
    · exact H
    · have h := (Hi d hd hdL).2
      have es : i+d+W.length-d=i+W.length := by omega
      unfold fsDiagonal at h
      rw [es,fsPair_add_length] at h
      exact (hp h).elim

theorem fsWindow_realized (hk : 3≤k) (hn : k+2≤n) {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (s : ℕ) :
    WordRealized n k (fsWindow W s n) := by
  obtain ⟨P,hP,rfl⟩ := hW
  have hn0 : 0<n := by omega
  let a := s%n
  refine ⟨shiftRank n a P,shiftRank_order hP (Nat.mod_lt _ hn0),?_⟩
  apply List.ext_getElem
  · simp [tape_length]
  · intro j hj hj'
    have hji : j<n := by simpa only [tape_length] using hj
    let i : Fin n := ⟨j,hji⟩
    have H := tape_get n k (shiftRank n a P) i
    rw [rankPair_shift hk hn] at H
    have H' := fsWindow_get (tape n k P) s n j hji
    rw [H',fsPair_actual (by omega)]
    change (tape n k (shiftRank n a P))[i.val]=_
    rw [H]
    congr 1
    apply Fin.ext
    change (j+a)%n=(s+j)%n
    unfold a
    rw [Nat.add_mod_mod,Nat.add_comm j s]

omit [Fintype C] in
def fsProj (w : C→ℝ) (K : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool) (a : ℕ) : ℝ :=
  colorMass w (projection K (ocoord k hk rev a))

/-- Local overlap witness for every unequal arrow of the good tape. -/
theorem fsGood_overlap (hn : k+2≤n) (hw : weightOK w) (ρ : ℝ) (hρ : 0<ρ)
    (hs : ∀ a,1≤a → a≤k → a∉S → (9/10:ℝ)<fsProj w K hk rev a)
    (hG : ∀ a∈G,1-ρ/2<fsProj w K hk rev a)
    (htiny : ∀ a,1≤a → a≤k → a∉tiny → ρ<fsProj w K hk rev a)
    (hkj : ∃ x∈K,∃ y∈K,x (ocoord k hk rev k)=y (ocoord k hk rev j))
    (h1u : ∃ x∈K,∃ y∈K,x (ocoord k hk rev 1)=y (ocoord k hk rev u))
    {L : ℕ} {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (hL : L≤k)
    (hgood : fsGoodTape k L S G tiny j u W) (i : ℕ)
    (hneq : (fsPair W i).1≠(fsPair W i).2) :
    ∃ x∈K,∃ y∈K,x (ocoord k hk rev (fsPair W i).1)=y (ocoord k hk rev (fsPair W i).2) := by
  have hlen := fsWordRealized_length hW
  obtain ⟨ha,ha',hb,hb'⟩ := fsPair_bounds hk hn hW i
  have H (a b : ℕ) (h : 1<fsProj w K hk rev a+fsProj w K hk rev b) :
      ∃ x∈K,∃ y∈K,x (ocoord k hk rev a)=y (ocoord k hk rev b) := by
    obtain ⟨c,hc1,hc2⟩ := colorMass_inter_exists hw (projection K (ocoord k hk rev a))
      (projection K (ocoord k hk rev b)) h
    obtain ⟨x,hx,hxc⟩ := mem_image.mp hc1
    obtain ⟨y,hy,hyc⟩ := mem_image.mp hc2
    exact ⟨x,hx,y,hy,hxc.trans hyc.symm⟩
  rcases fsGoodTape_at (by omega) (by omega) hgood i hneq with ⟨hs1,hs2⟩|⟨_,hk'|h1'|⟨hg,ht⟩|⟨hg,ht⟩⟩
  · exact H _ _ (by linarith [hs _ ha ha' hs1,hs _ hb hb' hs2])
  · rw [hk']; exact hkj
  · rw [h1']; exact h1u
  · exact H _ _ (by linarith [hG _ hg,htiny _ hb hb' ht])
  · exact H _ _ (by linarith [hG _ hg,htiny _ ha ha' ht])

/-- Complete actual good-tape closure using the palette-independent long
kernel tests and arbitrary dense pair chunks. -/
theorem fsGood_closes (F : FullTapeFamily b n k) (hL : fsL b<k) (hw : weightOK w)
    (hK : K=kernel w T (fsTests F hk)) (hne : K.Nonempty)
    (ρ : ℝ) (hρ : 0<ρ)
    (hs : ∀ a,1≤a → a≤k → a∉S → (9/10:ℝ)<fsProj w K hk rev a)
    (hpairs : ∀ a c,1≤a → a≤k → 1≤c → c≤k → a≠c → a∉S → c∉S →
      (9/10:ℝ)<pairMass w (pairProjection K (ocoord k hk rev a) (ocoord k hk rev c)))
    (hG : ∀ a∈G,1-ρ/2<fsProj w K hk rev a)
    (htiny : ∀ a,1≤a → a≤k → a∉tiny → ρ<fsProj w K hk rev a)
    (hkj : ∃ x∈K,∃ y∈K,x (ocoord k hk rev k)=y (ocoord k hk rev j))
    (h1u : ∃ x∈K,∃ y∈K,x (ocoord k hk rev 1)=y (ocoord k hk rev u))
    {W : List (ℕ×ℕ)} (hW : W∈F.tapes) (hgood : fsGoodTape k (fsL b) S G tiny j u W) :
    Admits n k hk hn T := by
  have hreal := F.realized W hW
  have hlen := fsWordRealized_length hreal
  have hKT : K⊆T := hK.symm ▸ kernel_subset w T (fsTests F hk)
  let L := fsL b
  have hmatch (i len : ℕ) : fsLinearMatch K hk rev (fsWindow W i len) := by
    intro p hp hneq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact fsGood_overlap hn hw ρ hρ hs hG htiny hkj h1u hreal (by omega) hgood (i+a) hneq
  have hpair (i len : ℕ) : fsLinearPair w K hk rev L (fsWindow W i len) := by
    intro A D B p q hV hp hq hdiag hshort
    let a := i+A.length
    let d := D.length+1
    have hp' : p=fsPair W a := by
      have H := fsWindow_subinterval W i len A [p] (D++q::B) (by simpa [List.append_assoc] using hV)
      simpa [fsWindow,a] using H
    have hq' : q=fsPair W (a+d) := by
      have H := fsWindow_subinterval W i len (A++[p]++D) [q] B (by simpa [List.append_assoc] using hV)
      simp [fsWindow,a,d,List.length_append,Nat.add_assoc] at H ⊢
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H
    have hD : D=fsWindow W (a+1) D.length := by
      have H := fsWindow_subinterval W i len (A++[p]) D (q::B) (by simpa [List.append_assoc] using hV)
      simpa [a,List.length_append,Nat.add_assoc] using H
    have hDiagShift : ∀ t,1≤t → t<d → fsDiagonal W (a+t) := by
      intro t ht ht'
      have H := fsWindow_allDiag (hD ▸ hdiag)
      have H' := H (t-1) (by dsimp [d] at ht'; omega)
      have e : a+1+(t-1)=a+t := by omega
      rwa [e] at H'
    have hsafe := fsNear_safe (k:=k) (S:=S) (G:=G) (tiny:=tiny) (j:=j) (u:=u)
      (W:=W) (L:=L) (by omega) (by omega) hgood a d
      (by dsimp [d]; omega) (by dsimp [d]; omega) (hp' ▸ hp) (hq' ▸ hq)
    have hdist := fsPair_gap_distinct hk hn hreal a d (by dsimp [d]; omega) (by dsimp [d]; omega) hDiagShift
    obtain ⟨h1,h1',h2,h2'⟩ := fsPair_bounds hk hn hreal a
    obtain ⟨h3,h3',h4,h4'⟩ := fsPair_bounds hk hn hreal (a+d)
    rw [hp',hq']
    exact ⟨lt_trans (by norm_num : (4/5:ℝ)<9/10) (hs _ h1 h1' hsafe.1.1),
      hpairs _ _ h2 h2' h3 h3' hdist hsafe.1.2 hsafe.2.1,
      lt_trans (by norm_num : (4/5:ℝ)<9/10) (hs _ h4 h4' hsafe.2.2)⟩
  have hjoin (i len : ℕ) : fsLinearJoin T K hk rev L (fsWindow W i len) := by
    intro A D B hV hshort hdiag x hx y hy
    let a := i+A.length
    have hD : D=fsWindow W a D.length := fsWindow_subinterval W i len A D B hV
    have Hdiag := fsWindow_allDiag (hD ▸ hdiag)
    have hDsplit : D=fsWindow W a L++fsWindow W (a+L) (D.length-L) := by
      rw [←fsWindow_append]
      have hsum : L+(D.length-L)=D.length := by omega
      rwa [hsum]
    have hxy := fsRun_connect F hk hn (by omega) hw rev hW a
      (fun t ht=>Hdiag t (by omega)) (hK ▸ hx) (hK ▸ hy)
    have htail : fsAllDiagonal (fsWindow W (a+L) (D.length-L)) := by
      intro p hp
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at ht
      have H := Hdiag (L+t) (by omega)
      unfold fsDiagonal at H
      simpa only [Nat.add_assoc] using H
    rw [hDsplit]
    exact mixed_join hxy (fs_hold_diagonal (hKT hy) _ htail)
  obtain ⟨i,hi,_,hiso⟩ := hgood.1
  let start := i+1
  have hdiag : ∀ a<L,fsDiagonal W (start+a) := by
    intro a ha
    simpa only [start,Nat.add_assoc,Nat.add_comm 1 a] using (hiso (a+1) (by omega) (by omega)).1
  have hspan : L+(n-L)=n := by omega
  have hsplit : fsWindow W start n=fsWindow W start L++fsWindow W (start+L) (n-L) := by
    rw [←fsWindow_append,hspan]
  obtain ⟨x,hx,y,hy,hrest⟩ := fs_linear_path hw hKT hne
    (fsWindow W (start+L) (n-L)) (hmatch _ _) (hpair _ _) (hjoin _ _)
  have hyx := fsRun_connect F hk hn (by omega) hw rev hW start hdiag (hK ▸ hy) (hK ▸ hx)
  have hclosed : MixedReach k hk rev T (fsWindow W start n) y y := by
    rw [hsplit]
    exact mixed_join hyx hrest
  exact admits_of_word hn (fsWindow_realized hk hn hreal start) (hKT hy) hclosed


end LSZTightCycles.GeneralCycle
