module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBlockSucc
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallPrefix
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallZSelect
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsTakeFlatten (B : List (List ℕ)) (q : ℕ) :
    B.flatten.take (B.take q).flatten.length=(B.take q).flatten := by
  have E : B.flatten=(B.take q).flatten++(B.drop q).flatten := by
    rw [←List.flatten_append,List.take_append_drop]
  rw [E,List.take_append_of_le_length (by omega),List.take_length]

theorem fsSmallFillerPieces_length {d N K L : ℕ} (p : FSSmallParams) (hd : 2≤d) :
    (fsSmallFillerPieces d N K L p).length=d+1 := by
  simp [fsSmallFillerPieces]
  omega

theorem fsSmallFillerPrefix_pieces {d N K L ℓ : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hℓ : 2≤ℓ)
    (hℓ' : ℓ<(fsSmallFillerPieces d N K L p).length) :
    ((fsSmallFillerPieces d N K L p).take ℓ).flatten =
      fsSmallF1 d N K p++fsSmallFB d N K p++
      (((List.range' 2 (d-2)).take (ℓ-2)).flatMap
        (fun c=>fsSegment d N K c (fsSmallNeutralPhase K L p c) N)) := by
  have Hlen := fsSmallFillerPieces_length (N:=N) (K:=K) (L:=L) p hd
  have he : ℓ=(ℓ-2)+2 := by omega
  have htake : ℓ-2≤((List.range' 2 (d-2)).map (fun c=>
      fsSegment d N K c (fsSmallNeutralPhase K L p c) N)).length := by simp; omega
  unfold fsSmallFillerPieces
  conv_lhs => rw [he]
  simp only [List.cons_append,List.nil_append,List.take_succ_cons,List.flatten_cons]
  rw [List.take_append_of_le_length htake,←List.map_take]
  simp [List.flatMap,List.append_assoc]

theorem fsSmallFillerBoundary_count {d N K L i ℓ : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N)
    (hℓ : 0<ℓ) (hℓ' : ℓ<(fsSmallFillerPieces d N K L p).length) :
    let t := ((fsSmallFillerPieces d N K L p).take ℓ).flatten.length
    let x := LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i ((fsSmallFiller d N K L p).take t)
    ∃ q≤d, ∃ f : Bool,
      p.z*K/N+q*K+(if f then (N-p.γ-p.ζ)*K/N else 0)≤x ∧
      x≤p.z*K/N+q*K+(if f then (N-p.γ-p.ζ)*K/N else 0)+2 := by
  have HF1 := fsSegment_bounds (d:=d) (c:=0) (a:=fsSmallHphase N K p+(p.α+p.β)*K)
    (m:=p.z) hN hKN (by omega : 0<d) hi
  rw [←fsListCount_segment] at HF1
  change p.z*K/N≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallF1 d N K p) ∧
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallF1 d N K p)≤p.z*K/N+1 at HF1
  have HFB := fsSegment_bounds (d:=d) (c:=1) (a:=fsSmallBphase N K p+(p.γ+p.ζ)*K)
    (m:=N-(p.γ+p.ζ)) hN hKN (by omega : 1<d) hi
  rw [←fsListCount_segment] at HFB
  change _≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallFB d N K p) ∧
    LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallFB d N K p)≤_ at HFB
  have Hsub : N-(p.γ+p.ζ)=N-p.γ-p.ζ := by omega
  rw [Hsub] at HFB
  dsimp only
  rw [←fsSmallFillerPieces_flatten,fsTakeFlatten]
  by_cases h1 : ℓ=1
  · subst ℓ
    refine ⟨0,by omega,false,?_⟩
    simp only [Nat.zero_mul,Nat.add_zero,Bool.false_eq_true,ite_false]
    have E : ((fsSmallFillerPieces d N K L p).take 1).flatten = fsSmallF1 d N K p := by
      simp [fsSmallFillerPieces]
    rw [E]
    omega
  · have h2 : 2≤ℓ := by omega
    rw [fsSmallFillerPrefix_pieces p hd h2 hℓ']
    let C := (List.range' 2 (d-2)).take (ℓ-2)
    have hC : ∀ c∈C,c<d := by
      intro c hc
      have HC := (List.mem_of_mem_take hc)
      rw [List.mem_range'_1] at HC
      omega
    have Hfull := fsListCount_full_flatMap (a:=fsSmallNeutralPhase K L p) C hC hN hKN hi
    have Hlen : C.length≤d := by
      dsimp [C]
      rw [List.length_take,List.length_range']
      omega
    refine ⟨C.length,Hlen,true,?_⟩
    simp only [ite_true,LSZTightCycles.ShortCycle.fsListCount_append]
    change _≤LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallF1 d N K p)+
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallFB d N K p)+
      LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (C.flatMap fun c=>fsSegment d N K c (fsSmallNeutralPhase K L p c) N) ∧ _
    rw [Hfull]
    omega

def fsSmallBoundaryTotal (d N K L i ℓ : ℕ) (p : FSSmallParams) (g h : Bool) : ℕ :=
  LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBminus d N K p)+
  LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i
    ((fsSmallFiller d N K L p).take ((fsSmallFillerPieces d N K L p).take ℓ).flatten.length)+
  (if g then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallHmid d N K p) else 0)+
  (if h then LSZTightCycles.ShortCycle.fsListCount (d*N) (d*K) i (fsSmallBmid d N K p) else 0)

theorem fsSmallBoundaryTotal_offset {d N K L i ℓ : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N)
    (hℓ : 0<ℓ) (hℓ' : ℓ<(fsSmallFillerPieces d N K L p).length) (g h : Bool) :
    ∃ c∈fsSmallOffsets d N K p.α p.β p.γ p.ζ,
      p.z*K/N+c≤fsSmallBoundaryTotal d N K L i ℓ p g h ∧
      fsSmallBoundaryTotal d N K L i ℓ p g h≤p.z*K/N+c+5 := by
  obtain ⟨q,hq,f,hl,hu⟩ := fsSmallFillerBoundary_count p hd hN hKN hi hℓ hℓ'
  have Hγ := fsSegment_bounds (d:=d) (c:=1) (a:=fsSmallBphase N K p) (m:=p.γ)
    hN hKN (by omega : 1<d) hi
  have Hβ := fsSegment_bounds (d:=d) (c:=0) (a:=fsSmallHphase N K p+p.α*K) (m:=p.β)
    hN hKN (by omega : 0<d) hi
  have Hζ := fsSegment_bounds (d:=d) (c:=1) (a:=fsSmallBphase N K p+p.γ*K) (m:=p.ζ)
    hN hKN (by omega : 1<d) hi
  rw [←fsListCount_segment] at Hγ Hβ Hζ
  let c := fsSmallOffset N K p.α p.β p.γ p.ζ q f g h
  refine ⟨c,fsSmallOffset_mem hq f g h,?_⟩
  unfold fsSmallBoundaryTotal fsSmallBminus fsSmallBmid fsSmallHmid
  rw [LSZTightCycles.ShortCycle.fsListCount_reverse,LSZTightCycles.ShortCycle.fsListCount_reverse]
  dsimp [c,fsSmallOffset]
  cases g <;> cases h <;> cases f <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at * <;> omega

theorem fsSmallBoundaryTotal_safe {d N K L i ℓ v : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hKN : K<N) (hi : i<d*N)
    (hℓ : 0<ℓ) (hℓ' : ℓ<(fsSmallFillerPieces d N K L p).length) (g h : Bool)
    (S : Finset ℕ)
    (hs : ∀ c∈fsSmallOffsets d N K p.α p.β p.γ p.ζ,p.z*K/N+c∉fsRankBall 10 S)
    (hv1 : v≤fsSmallBoundaryTotal d N K L i ℓ p g h+2)
    (hv2 : fsSmallBoundaryTotal d N K L i ℓ p g h≤v+2) :
    v∉S := by
  obtain ⟨c,hc,h1,h2⟩ := fsSmallBoundaryTotal_offset p hd hN hKN hi hℓ hℓ' g h
  exact fsRankBall_avoid (hs c hc) (by omega) (by omega)

end LSZTightCycles.GeneralCycle
