module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallRankBounds
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

def fsSmallLocalRank (d N K L : ℕ) (p : FSSmallParams) (v i : Fin (d*N)) : ℕ :=
  rankCount (fsRank (fsSmallOrder d N K L p)) (edge (d*K) i) v+1

theorem fsHead_index {A : List ℕ} {v : ℕ} (h : A.head?=some v) :
    ∃ hq : 0 < A.length, A[0]=v := by
  have hn : A ≠ [] := by intro H; simp [H] at h
  have hq : 0 < A.length := List.length_pos_iff.mpr hn
  refine ⟨hq,?_⟩
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hq] at h
  exact Option.some.inj h

theorem fsLast_index {A : List ℕ} {v : ℕ} (h : A.getLast?=some v) :
    ∃ hq : A.length-1 < A.length, A[A.length-1]=v := by
  have hn : A ≠ [] := by intro H; simp [H] at h
  have hq : A.length-1 < A.length := by have := List.length_pos_iff.mpr hn; omega
  refine ⟨hq,?_⟩
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hq] at h
  exact Option.some.inj h

theorem fsSmallCount_take_succ {d N K i q : ℕ} (A : List ℕ) (hq : q < A.length) :
    fsSmallCount d N K i (A.take q) ≤ fsSmallCount d N K i (A.take (q+1)) ∧
      fsSmallCount d N K i (A.take (q+1)) ≤ fsSmallCount d N K i (A.take q)+1 := by
  rw [List.take_succ_eq_append_getElem hq]
  unfold fsSmallCount
  rw [LSZTightCycles.ShortCycle.fsListCount_append]
  have H : LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i [A[q]] ≤ 1 := by
    unfold LSZTightCycles.ShortCycle.fsListCount
    exact List.length_filter_le _ _
  omega

theorem fsSmallCount_last {d N K : ℕ} (A : List ℕ) (v i : Fin (d*N))
    (hk : d*K ≤ d*N) (hv : A.getLast?=some v.val) (hvi : v∈edge (d*K) i) :
    fsSmallCount d N K i.val (A.take (A.length-1))+1=fsSmallCount d N K i.val A := by
  obtain ⟨hq,he⟩ := fsLast_index hv
  have H : A.take (A.length-1)++[v.val]=A := by
    rw [←he,List.take_append_getElem hq,show A.length-1+1=A.length by omega,List.take_length]
  have H' := congrArg (fsSmallCount d N K i.val) H
  unfold fsSmallCount at H'
  rw [LSZTightCycles.ShortCycle.fsListCount_append] at H'
  have hvw := (fs_window_edge hk i v).mpr hvi
  simpa [fsSmallCount,LSZTightCycles.ShortCycle.fsListCount,hvw] using H'

theorem fsSmallHmid_head_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N))
    (hv : (fsSmallHmid d N K p).head?=some v.val) :
    fsSmallLocalRank d N K L p v i∉S := by
  obtain ⟨hq,he⟩ := fsHead_index hv
  have H := fsSmallRankCount_Hmid h.layout v i 0 hq he
  unfold fsSmallLocalRank
  rw [H]
  simp only [List.take_zero,fsSmallCount,LSZTightCycles.ShortCycle.fsListCount,List.filter_nil,List.length_nil,add_zero]
  have H' := fsSmallHbase_target_gap h i
  exact fsRankBall_avoid h.hjSafe (by omega) (by omega)

theorem fsSmallHmid_last_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N))
    (hv : (fsSmallHmid d N K p).getLast?=some v.val) (hvi : v∈edge (d*K) i) :
    fsSmallLocalRank d N K L p v i∉S := by
  obtain ⟨hq,he⟩ := fsLast_index hv
  have H := fsSmallRankCount_Hmid h.layout v i _ hq he
  have Hlast := fsSmallCount_last (fsSmallHmid d N K p) v i (by have := h.layout.hn; omega) hv hvi
  have Hgap := fsSmallHbase_target_gap h i
  obtain ⟨_,_,Hl,Hu,_,_,_,_⟩ := fsSmallCount_bounds h.layout i
  have E : fsSmallLocalRank d N K L p v i=fsSmallHbase d N K L i.val p+
      fsSmallCount d N K i.val (fsSmallHmid d N K p) := by
    unfold fsSmallLocalRank
    rw [H]
    omega
  rw [E]
  exact fsRankBall_avoid h.hjβSafe (by omega) (by omega)

theorem fsSmallBmid_head_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N))
    (hv : (fsSmallBmid d N K p).head?=some v.val) :
    fsSmallLocalRank d N K L p v i∉S := by
  obtain ⟨hq,he⟩ := fsHead_index hv
  have H := fsSmallRankCount_Bmid h v i 0 hq he
  unfold fsSmallLocalRank
  rw [H]
  simp only [List.take_zero,fsSmallCount,LSZTightCycles.ShortCycle.fsListCount,List.filter_nil,List.length_nil,add_zero]
  have Hgap := fsSmallBbase_target_gap h i
  obtain ⟨_,_,_,_,_,_,Hl,Hu⟩ := fsSmallCount_bounds h.layout i
  exact fsRankBall_avoid h.huζSafe (by omega) (by omega)

theorem fsSmallBmid_last_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N))
    (hv : (fsSmallBmid d N K p).getLast?=some v.val) (hvi : v∈edge (d*K) i) :
    fsSmallLocalRank d N K L p v i∉S := by
  obtain ⟨hq,he⟩ := fsLast_index hv
  have H := fsSmallRankCount_Bmid h v i _ hq he
  have Hlast := fsSmallCount_last (fsSmallBmid d N K p) v i (by have := h.layout.hn; omega) hv hvi
  have Hgap := fsSmallBbase_target_gap h i
  have E : fsSmallLocalRank d N K L p v i=fsSmallBbase d N K L i.val p+
      fsSmallCount d N K i.val (fsSmallBmid d N K p) := by
    unfold fsSmallLocalRank
    rw [H]
    omega
  rw [E]
  exact fsRankBall_avoid h.huSafe (by omega) (by omega)

theorem fsSmallComponents_count {d N K L : ℕ} {p : FSSmallParams}
    (h : FSSmallLayout d N K L p) (i : Fin (d*N)) :
    fsSmallCount d N K i.val (fsSmallBminus d N K p)+fsSmallCount d N K i.val (fsSmallFiller d N K L p)+
      fsSmallCount d N K i.val (fsSmallHmid d N K p)+fsSmallCount d N K i.val (fsSmallBmid d N K p)+
      fsSmallCount d N K i.val (fsSmallHplus d N K p)=d*K := by
  have H := fsSmallFull_count p h.hd h.hN h.hKN i.isLt (L:=L)
  unfold fsSmallFull at H
  rw [fsSmallHParts d N K p h.hH.le,fsSmallBParts d N K p h.hB.le] at H
  simp only [LSZTightCycles.ShortCycle.fsListCount_append,LSZTightCycles.ShortCycle.fsListCount_reverse] at H
  unfold fsSmallCount fsSmallFiller
  simp only [LSZTightCycles.ShortCycle.fsListCount_append]
  omega

theorem fsSmallFiller_cutH_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallFiller d N K L p).length) (hv : (fsSmallFiller d N K L p)[q]=v.val)
    (hc : q=p.s ∨ q+1=p.s) : fsSmallLocalRank d N K L p v i∉S := by
  have H := fsSmallRankCount_filler h.layout v i q hq hv
  have Hg := fsSmallHbase_target_gap h i
  obtain ⟨_,_,Hβl,Hβu,_,_,_,_⟩ := fsSmallCount_bounds h.layout i
  rcases hc with rfl|hc
  · have E : fsSmallLocalRank d N K L p v i=fsSmallHbase d N K L i.val p+
        fsSmallCount d N K i.val (fsSmallHmid d N K p)+1 := by
      unfold fsSmallLocalRank fsSmallHbase
      rw [H]
      have hne := h.cut_ne
      split_ifs  <;> omega
    rw [E]
    exact fsRankBall_avoid h.hjβSafe (by omega) (by omega)
  · have Ht := fsSmallCount_take_succ (i:=i.val) (d:=d) (N:=N) (K:=K) (fsSmallFiller d N K L p) hq
    rw [hc] at Ht
    unfold fsSmallLocalRank
    rw [H]
    have hb := h.cut_ne
    unfold fsSmallHbase at Hg
    split_ifs at *  <;> exact fsRankBall_avoid h.hjSafe (by omega) (by omega)

theorem fsSmallFiller_cutB_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallFiller d N K L p).length) (hv : (fsSmallFiller d N K L p)[q]=v.val)
    (hc : q=p.t ∨ q+1=p.t) : fsSmallLocalRank d N K L p v i∉S := by
  have H := fsSmallRankCount_filler h.layout v i q hq hv
  have Hg := fsSmallBbase_target_gap h i
  obtain ⟨_,_,_,_,_,_,Hζl,Hζu⟩ := fsSmallCount_bounds h.layout i
  rcases hc with rfl|hc
  · have E : fsSmallLocalRank d N K L p v i=fsSmallBbase d N K L i.val p+
        fsSmallCount d N K i.val (fsSmallBmid d N K p)+1 := by
      unfold fsSmallLocalRank fsSmallBbase
      rw [H]
      have hne := h.cut_ne
      split_ifs  <;> omega
    rw [E]
    exact fsRankBall_avoid h.huSafe (by omega) (by omega)
  · have Ht := fsSmallCount_take_succ (i:=i.val) (d:=d) (N:=N) (K:=K) (fsSmallFiller d N K L p) hq
    rw [hc] at Ht
    unfold fsSmallLocalRank
    rw [H]
    have hb := h.cut_ne
    unfold fsSmallBbase at Hg
    split_ifs at *  <;> exact fsRankBall_avoid h.huζSafe (by omega) (by omega)

theorem fsSmallFiller_original_safe {d N K L j u : ℕ} {p : FSSmallParams} {S : Finset ℕ}
    (h : FSSmallRankCert d N K L j u p S) (v i : Fin (d*N)) (q : ℕ)
    (hq : q < (fsSmallFiller d N K L p).length) (hv : (fsSmallFiller d N K L p)[q]=v.val)
    (hvi : v∈edge (d*K) i)
    (hc : fsBlockBoundary (fsSmallFillerPieces d N K L p) q ∨
      fsBlockBoundary (fsSmallFillerPieces d N K L p) (q+1)) :
    fsSmallLocalRank d N K L p v i∉S := by
  let F := fsSmallFiller d N K L p
  let B := fsSmallFillerPieces d N K L p
  have H := fsSmallRankCount_filler h.layout v i q hq hv
  obtain ⟨ℓ,hℓ,hE⟩ : ∃ ℓ ≤ B.length, q=(B.take ℓ).flatten.length ∨ q+1=(B.take ℓ).flatten.length := by
    rcases hc with hc|hc
    · obtain ⟨l,hl,he⟩ := hc; exact ⟨l,hl,Or.inl he⟩
    · obtain ⟨l,hl,he⟩ := hc; exact ⟨l,hl,Or.inr he⟩
  by_cases h0 : ℓ=0
  · subst ℓ
    have Hq : q=0 := by simp [B] at hE; omega
    subst q
    unfold fsSmallLocalRank
    rw [H]
    have hs := h.layout.hs
    have ht := h.layout.ht
    simp only [List.take_zero,ite_eq_right (by omega : ¬p.s ≤ 0),ite_eq_right (by omega : ¬p.t ≤ 0)]
    have Hnil : fsSmallCount d N K i.val []=0 := rfl
    rw [Hnil]
    obtain ⟨_,_,_,_,Hl,Hu,_,_⟩ := fsSmallCount_bounds h.layout i
    exact fsRankBall_avoid h.hγsafe (by omega) (by omega)
  by_cases hLast : ℓ=B.length
  · have E : (B.take ℓ).flatten.length=F.length := by rw [hLast,List.take_length]; exact congrArg List.length (fsSmallFillerPieces_flatten d N K L p)
    have Hq : q+1=F.length := by rw [E] at hE; change q < F.length at hq; omega
    have Hlast : F.getLast?=some v.val := by
      rw [List.getLast?_eq_getElem?,show F.length-1=q by omega,List.getElem?_eq_getElem hq,hv]
    have Hcnt := fsSmallCount_last F v i (by have := h.layout.hn; omega) Hlast hvi
    have Hcnt' : fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take q)+1=
        fsSmallCount d N K i.val (fsSmallFiller d N K L p) := by
      change fsSmallCount d N K i.val (F.take q)+1=fsSmallCount d N K i.val F
      rw [show F.length-1=q by omega] at Hcnt
      exact Hcnt
    have Htot := fsSmallComponents_count h.layout i
    obtain ⟨Hl,Hu,_,_,_,_,_,_⟩ := fsSmallCount_bounds h.layout i
    have hs : p.s ≤ q := by
      have hh := h.layout.hs'
      change p.s < F.length at hh
      omega
    have ht : p.t ≤ q := by
      have hh := h.layout.ht'
      change p.t < F.length at hh
      omega
    unfold fsSmallLocalRank
    rw [H,ite_eq_left hs,ite_eq_left ht]
    exact fsRankBall_avoid h.hαsafe (by omega) (by omega)
  · let t := (B.take ℓ).flatten.length
    have Hr : fsSmallCount d N K i.val (F.take q) ≤ fsSmallCount d N K i.val (F.take t) ∧
      fsSmallCount d N K i.val (F.take t) ≤ fsSmallCount d N K i.val (F.take q)+1 := by
      rcases hE with he|he
      · change q=t at he; rw [he]; omega
      · change q+1=t at he
        rw [←he]
        exact fsSmallCount_take_succ F hq
    let g : Bool := decide (p.s ≤ q)
    let b' : Bool := decide (p.t ≤ q)
    have hℓpos : 0 < ℓ := by omega
    have hℓlt : ℓ < (fsSmallFillerPieces d N K L p).length := by
      change ℓ<B.length
      omega
    have Htotal := fsSmallBoundaryTotal_safe p h.layout.hd h.layout.hN h.layout.hKN i.isLt
      hℓpos hℓlt g b' S h.hOffset (v:=fsSmallLocalRank d N K L p v i)
    have Hclose : fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take q)≤
        fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take ((fsSmallFillerPieces d N K L p).take ℓ).flatten.length) ∧
        fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take ((fsSmallFillerPieces d N K L p).take ℓ).flatten.length)≤
        fsSmallCount d N K i.val ((fsSmallFiller d N K L p).take q)+1 := Hr
    apply Htotal
    all_goals
      unfold fsSmallBoundaryTotal fsSmallLocalRank
      rw [H]
      unfold fsSmallCount at Hclose ⊢
      dsimp [g,b']
      simp only [decide_eq_true_eq]
      omega

end LSZTightCycles.GeneralCycle
