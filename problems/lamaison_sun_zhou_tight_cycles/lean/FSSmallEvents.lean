module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBlockSucc
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallAnchors
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSNeutralPhase
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

def fsSmallHpre (d N K : ℕ) (p : FSSmallParams) := fsChain d N K 0 p.a (N-p.α)
def fsSmallBpre (d N K : ℕ) (p : FSSmallParams) := fsChain d N K 1 p.b (N-p.γ)
def fsSmallHend (d N K : ℕ) (p : FSSmallParams) := fsChain d N K 0 p.a p.β
def fsSmallBend (d N K : ℕ) (p : FSSmallParams) := fsChain d N K 1 p.b p.ζ
def fsSmallHsplit (d N K : ℕ) (p : FSSmallParams) := fsChain d N K 0 p.a (p.β+p.z)
def fsSmallHA' (d N : ℕ) (p : FSSmallParams) := fsPhys d N 0 p.a
def fsSmallBA' (d N : ℕ) (p : FSSmallParams) := fsPhys d N 1 p.b
def fsSmallActiveEvents (d N K : ℕ) (p : FSSmallParams) : Finset ℕ :=
  {fsSmallHpre d N K p,fsSmallBpre d N K p,fsSmallHend d N K p,fsSmallBend d N K p,
    fsSmallHsplit d N K p,fsSmallHA' d N p,fsSmallBA' d N p}
def fsSmallNeutralEvents (d N L : ℕ) (p : FSSmallParams) : Finset ℕ :=
  (Ico 2 d).image (fsNeutralWrap d N L p.off)
def fsSmallFixedEvents (d N K L : ℕ) (p : FSSmallParams) : Finset ℕ :=
  fsSmallActiveEvents d N K p ∪ fsSmallNeutralEvents d N L p

theorem fsSmallFixedEvents_card (d N K L : ℕ) (p : FSSmallParams) :
    (fsSmallFixedEvents d N K L p).card ≤ d+7 := by
  unfold fsSmallFixedEvents
  have H1 : (fsSmallActiveEvents d N K p).card ≤ 7 := by
    unfold fsSmallActiveEvents
    calc
      _  ≤  _+1 := card_insert_le _ _
      _  ≤  (_+1)+1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _  ≤  ((_+1)+1)+1 := by gcongr; exact card_insert_le _ _
      _  ≤  (((_+1)+1)+1)+1 := by gcongr; exact card_insert_le _ _
      _  ≤  ((((_+1)+1)+1)+1)+1 := by gcongr; exact card_insert_le _ _
      _  ≤  (((((_+1)+1)+1)+1)+1)+1 := by gcongr; exact card_insert_le _ _
      _ = 7 := by simp
  have H2 : (fsSmallNeutralEvents d N L p).card ≤ d := by
    unfold fsSmallNeutralEvents
    exact card_image_le.trans (by rw [Nat.card_Ico]; omega)
  exact (card_union_le _ _).trans (by omega)

theorem fsChain_shift (d N K c a s t : ℕ) :
    fsChain d N K c (a+s*K) t=fsChain d N K c a (s+t) := by
  unfold fsChain
  congr 1
  ring

theorem fsSegment_last_val {d N K c a m : ℕ} (hm : 0 < m) :
    (fsSegment d N K c a m).getLast?=some (fsChain d N K c a (m-1)) := by
  have h : (fsSegment d N K c a m) ≠ [] := by
    intro he
    have H := congrArg List.length he
    rw [fsSegment_length] at H
    simp at H
    omega
  rw [List.getLast?_eq_some_getLast h,List.getLast_eq_getElem]
  simp [fsSegment]

theorem fsSmallHplus_last {d N K : ℕ} (p : FSSmallParams)
    (hα : 0 < p.α) (hα' : p.α ≤ N) :
    (fsSmallHplus d N K p).getLast?=some (fsSmallHA' d N p) := by
  unfold fsSmallHplus fsSmallHphase fsSmallHA'
  rw [fsSegment_last_val hα,fsChain_shift]
  have E : N+1-p.α+(p.α-1)=0+N := by omega
  rw [E,fsChain_period]
  simp [fsChain]

theorem fsSmallHmid_last {d N K : ℕ} (p : FSSmallParams)
    (_hα : 0 < p.α) (hα' : p.α ≤ N) (hβ : 0 < p.β) :
    (fsSmallHmid d N K p).getLast?=some (fsSmallHend d N K p) := by
  unfold fsSmallHmid fsSmallHphase fsSmallHend
  rw [fsSegment_last_val hβ,fsChain_shift,fsChain_shift]
  have E : N+1-p.α+(p.α+(p.β-1))=p.β+N := by omega
  rw [E,fsChain_period]

theorem fsSmallF1_last {d N K : ℕ} (p : FSSmallParams)
    (_hα : 0 < p.α) (hα' : p.α ≤ N) (hz : 0 < p.z) :
    (fsSmallF1 d N K p).getLast?=some (fsSmallHsplit d N K p) := by
  unfold fsSmallF1 fsSmallHphase fsSmallHsplit
  rw [fsSegment_last_val hz,fsChain_shift,fsChain_shift]
  have E : N+1-p.α+(p.α+p.β+(p.z-1))=(p.β+p.z)+N := by omega
  rw [E,fsChain_period]

theorem fsSmallF2_last {d N K : ℕ} (p : FSSmallParams)
    (_hα : 0 < p.α) (h : p.α+p.β+p.z < N) :
    (fsSmallF2 d N K p).getLast?=some (fsSmallHpre d N K p) := by
  unfold fsSmallF2 fsSmallHphase fsSmallHpre
  rw [fsSegment_last_val (by omega),fsChain_shift,fsChain_shift]
  have E : N+1-p.α+(p.α+p.β+p.z+(N-(p.α+p.β+p.z)-1))=(N-p.α)+N := by omega
  rw [E,fsChain_period]

theorem fsSmallBminus_head {d N K : ℕ} (p : FSSmallParams)
    (hγ : 0 < p.γ) (hγ' : p.γ ≤ N) :
    (fsSmallBminus d N K p).head?=some (fsSmallBA' d N p) := by
  unfold fsSmallBminus fsSmallBphase fsSmallBA'
  rw [List.head?_reverse,fsSegment_last_val hγ,fsChain_shift]
  have E : N+1-p.γ+(p.γ-1)=0+N := by omega
  rw [E,fsChain_period]
  simp [fsChain]

theorem fsSmallBmid_head {d N K : ℕ} (p : FSSmallParams)
    (_hγ : 0 < p.γ) (hγ' : p.γ ≤ N) (hζ : 0 < p.ζ) :
    (fsSmallBmid d N K p).head?=some (fsSmallBend d N K p) := by
  unfold fsSmallBmid fsSmallBphase fsSmallBend
  rw [List.head?_reverse,fsSegment_last_val hζ,fsChain_shift,fsChain_shift]
  have E : N+1-p.γ+(p.γ+(p.ζ-1))=p.ζ+N := by omega
  rw [E,fsChain_period]

theorem fsSmallFB_last {d N K : ℕ} (p : FSSmallParams)
    (_hγ : 0 < p.γ) (h : p.γ+p.ζ < N) :
    (fsSmallFB d N K p).getLast?=some (fsSmallBpre d N K p) := by
  unfold fsSmallFB fsSmallBphase fsSmallBpre
  rw [fsSegment_last_val (by omega),fsChain_shift,fsChain_shift]
  have E : N+1-p.γ+(p.γ+p.ζ+(N-(p.γ+p.ζ)-1))=(N-p.γ)+N := by omega
  rw [E,fsChain_period]

theorem fsSmallFillerPieces_last {d N K L : ℕ} (p : FSSmallParams)
    (hN : 0 < N) (hα : 0 < p.α) (hγ : 0 < p.γ) (hz : 0 < p.z)
    (hH : p.α+p.β+p.z < N) (hB : p.γ+p.ζ < N)
    {A : List ℕ} {v : ℕ} (hA : A∈fsSmallFillerPieces d N K L p)
    (hv : A.getLast?=some v) : v∈fsSmallFixedEvents d N K L p := by
  simp only [fsSmallFillerPieces,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hA
  rcases hA with ((hA|hA)|hA)|hA
  · subst A
    rw [fsSmallF1_last p hα (by omega) hz] at hv
    simp only [Option.some.injEq] at hv
    subst v
    exact mem_union_left _ (by simp [fsSmallActiveEvents])
  · subst A
    rw [fsSmallFB_last p hγ hB] at hv
    simp only [Option.some.injEq] at hv
    subst v
    exact mem_union_left _ (by simp [fsSmallActiveEvents])
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hA
    rw [fsSegment_last_val hN] at hv
    rw [fsSmallNeutralPhase,fsNeutralWrap_last hN] at hv
    simp only [Option.some.injEq] at hv
    subst v
    apply mem_union_right _
    apply mem_image.mpr
    rw [List.mem_range'_1] at hc
    exact ⟨c,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
  · subst A
    rw [fsSmallF2_last p hα hH] at hv
    simp only [Option.some.injEq] at hv
    subst v
    exact mem_union_left _ (by simp [fsSmallActiveEvents])

end LSZTightCycles.GeneralCycle
