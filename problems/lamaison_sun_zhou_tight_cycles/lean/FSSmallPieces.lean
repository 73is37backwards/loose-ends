module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainLists
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallList
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

/-- Ten natural parameters of a small-divisor rank order. The first two are
compressed row anchors in residues 0 and 1; the last two are filler cuts. -/
structure FSSmallParams where
  a : ℕ
  b : ℕ
  α : ℕ
  β : ℕ
  γ : ℕ
  ζ : ℕ
  z : ℕ
  off : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq

def fsSmallHphase (N K : ℕ) (p : FSSmallParams) := p.a+(N+1-p.α)*K
def fsSmallBphase (N K : ℕ) (p : FSSmallParams) := p.b+(N+1-p.γ)*K
def fsSmallHplus (d N K : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 0 (fsSmallHphase N K p) p.α
def fsSmallHmid (d N K : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 0 (fsSmallHphase N K p+p.α*K) p.β
def fsSmallF1 (d N K : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 0 (fsSmallHphase N K p+(p.α+p.β)*K) p.z
def fsSmallF2 (d N K : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 0 (fsSmallHphase N K p+(p.α+p.β+p.z)*K) (N-(p.α+p.β+p.z))
def fsSmallBminus (d N K : ℕ) (p : FSSmallParams) :=
  (fsSegment d N K 1 (fsSmallBphase N K p) p.γ).reverse
def fsSmallBmid (d N K : ℕ) (p : FSSmallParams) :=
  (fsSegment d N K 1 (fsSmallBphase N K p+p.γ*K) p.ζ).reverse
def fsSmallFB (d N K : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 1 (fsSmallBphase N K p+(p.γ+p.ζ)*K) (N-(p.γ+p.ζ))
def fsSmallNeutralPhase (K L : ℕ) (p : FSSmallParams) (c : ℕ) :=
  p.off+c*(4*L+2)+K
def fsSmallNeutral (d N K L : ℕ) (p : FSSmallParams) :=
  (List.range' 2 (d-2)).flatMap (fun c=>fsSegment d N K c (fsSmallNeutralPhase K L p c) N)
def fsSmallFiller (d N K L : ℕ) (p : FSSmallParams) :=
  fsSmallF1 d N K p++fsSmallFB d N K p++fsSmallNeutral d N K L p++fsSmallF2 d N K p
def fsSmallOrder (d N K L : ℕ) (p : FSSmallParams) :=
  fsSmallBminus d N K p++
  fsInsertTwo (fsSmallFiller d N K L p) (fsSmallHmid d N K p) (fsSmallBmid d N K p) p.s p.t++
  fsSmallHplus d N K p

def fsSmallFull (d N K L : ℕ) (p : FSSmallParams) :=
  fsSegment d N K 0 (fsSmallHphase N K p) N++
  fsSegment d N K 1 (fsSmallBphase N K p) N++
  fsSmallNeutral d N K L p

theorem fsSmallHParts (d N K : ℕ) (p : FSSmallParams)
    (h : p.α+p.β+p.z ≤ N) :
    fsSegment d N K 0 (fsSmallHphase N K p) N=
      fsSmallHplus d N K p++fsSmallHmid d N K p++fsSmallF1 d N K p++fsSmallF2 d N K p := by
  have E : p.α+p.β+p.z+(N-(p.α+p.β+p.z))=N := by omega
  conv_lhs => rw [←E]
  rw [fsSegment_append,fsSegment_append,fsSegment_append,E]
  rfl

theorem fsSmallBParts (d N K : ℕ) (p : FSSmallParams)
    (h : p.γ+p.ζ ≤ N) :
    fsSegment d N K 1 (fsSmallBphase N K p) N=
      (fsSmallBminus d N K p).reverse++(fsSmallBmid d N K p).reverse++fsSmallFB d N K p := by
  have E : p.γ+p.ζ+(N-(p.γ+p.ζ))=N := by omega
  conv_lhs => rw [←E]
  rw [fsSegment_append,fsSegment_append,E]
  simp [fsSmallBminus,fsSmallBmid,fsSmallFB]

theorem fsSmallOrder_perm (d N K L : ℕ) (p : FSSmallParams)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N) :
    (fsSmallOrder d N K L p).Perm (fsSmallFull d N K L p) := by
  unfold fsSmallOrder
  have H := (fsInsertTwo_perm (fsSmallFiller d N K L p) (fsSmallHmid d N K p)
    (fsSmallBmid d N K p) p.s p.t).append_left (fsSmallBminus d N K p)
  apply (H.append_right (fsSmallHplus d N K p)).trans
  unfold fsSmallFull fsSmallFiller
  rw [fsSmallHParts d N K p hH,fsSmallBParts d N K p hB]
  apply List.perm_iff_count.mpr
  intro v
  simp only [List.count_append,List.count_reverse]
  omega

theorem fsSmallNeutral_length (d N K L : ℕ) (p : FSSmallParams) :
    (fsSmallNeutral d N K L p).length=(d-2)*N := by
  unfold fsSmallNeutral
  rw [List.length_flatMap]
  simp only [fsSegment_length,List.map_const',List.length_range',
    List.sum_replicate_nat]

theorem fsSmallNeutral_mem {d N K L : ℕ} (p : FSSmallParams) {v : ℕ}
    (hv : v∈fsSmallNeutral d N K L p) :
    ∃ c, 2≤c ∧ c<d ∧ v∈fsSegment d N K c (fsSmallNeutralPhase K L p c) N := by
  obtain ⟨c,hc,hv'⟩ := List.mem_flatMap.mp hv
  rw [List.mem_range'_1] at hc
  exact ⟨c,by omega,by omega,hv'⟩

theorem fsSmallNeutral_nodup {d N K L : ℕ} (p : FSSmallParams)
    (hK : Nat.Coprime K N) :
    (fsSmallNeutral d N K L p).Nodup := by
  unfold fsSmallNeutral
  apply List.nodup_flatMap.mpr
  constructor
  · intro c hc
    rw [List.mem_range'_1] at hc
    apply fsSegment_nodup hK (by omega) (by omega)
  · apply List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s:=2) (n:=d-2))
    intro c c' hc hc' hcc
    rw [List.mem_range'_1] at hc hc'
    intro v hv hv'
    have h1 := fsSegment_vertex_residue (by omega : c<d) hv
    have h2 := fsSegment_vertex_residue (by omega : c'<d) hv'
    exact hcc (h1.symm.trans h2)

theorem fsSmallFull_length {d N K L : ℕ} (p : FSSmallParams) (hd : 2≤d) :
    (fsSmallFull d N K L p).length=d*N := by
  unfold fsSmallFull
  simp only [List.length_append,fsSegment_length,fsSmallNeutral_length]
  calc
    _ = (2+(d-2))*N := by ring
    _ = d*N := by rw [show 2+(d-2)=d by omega]

theorem fsSmallFull_bound {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) : ∀ v∈fsSmallFull d N K L p,v<d*N := by
  intro v hv
  unfold fsSmallFull at hv
  simp only [List.mem_append] at hv
  rcases hv with (hv|hv)|hv
  · exact fsSegment_vertex_bound hN (by omega : 0<d) hv
  · exact fsSegment_vertex_bound hN (by omega : 1<d) hv
  · obtain ⟨c,hc,hcd,hv'⟩ := fsSmallNeutral_mem p hv
    exact fsSegment_vertex_bound hN hcd hv'

theorem fsSmallFull_nodup {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hK : Nat.Coprime K N) :
    (fsSmallFull d N K L p).Nodup := by
  unfold fsSmallFull
  apply List.nodup_append.mpr
  refine ⟨?_,fsSmallNeutral_nodup p hK,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨fsSegment_nodup hK (by omega : 0<d) (by omega),
      fsSegment_nodup hK (by omega : 1<d) (by omega),?_⟩
    intro x hx y hy he
    have H := fsSegment_vertex_residue (by omega : 0<d) hx
    have H' := fsSegment_vertex_residue (by omega : 1<d) hy
    subst y
    omega
  · intro x hx y hy he
    obtain ⟨c,hc,hcd,hy'⟩ := fsSmallNeutral_mem p hy
    have H := fsSegment_vertex_residue hcd hy'
    subst y
    rcases List.mem_append.mp hx with hx|hx
    · have H' := fsSegment_vertex_residue (by omega : 0<d) hx
      omega
    · have H' := fsSegment_vertex_residue (by omega : 1<d) hx
      omega

theorem fsSmallOrder_spec {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hK : Nat.Coprime K N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N) :
    let O := fsSmallOrder d N K L p
    O.Nodup ∧ O.length=d*N ∧ (∀ v∈O,v<d*N) := by
  have H := fsSmallOrder_perm d N K L p hH hB
  refine ⟨H.nodup_iff.mpr (fsSmallFull_nodup p hd hK),H.length_eq.trans (fsSmallFull_length p hd),?_⟩
  intro v hv
  exact fsSmallFull_bound p hd hN v (H.mem_iff.mp hv)

theorem fsSmallOrder_rank {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2≤d) (hN : 0<N) (hK : Nat.Coprime K N)
    (hH : p.α+p.β+p.z ≤ N) (hB : p.γ+p.ζ ≤ N) :
    RankOrder (d*N) (fsRank (fsSmallOrder d N K L p)) := by
  obtain ⟨hnd,hlen,hb⟩ := fsSmallOrder_spec p hd hN hK hH hB (L:=L)
  exact fsRank_order hnd hlen hb

end LSZTightCycles.GeneralCycle
