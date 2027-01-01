module
public import problems.erdos_nathanson_minimal_representations.lean.TagData
public import problems.erdos_nathanson_minimal_representations.lean.Coverage
public import problems.erdos_nathanson_minimal_representations.lean.Stage
@[expose] public section
namespace MinimalBasis

/-- The first block leaves at most `K` holes in an otherwise full interval,
    followed by the sparse tags around `B`. Its h-fold sumset already covers
    the beginning of the next clean block at U. -/
structure LowBlock (h k : ℕ) (e : Stage k) (a R : ℕ) where
  low : Finset ℕ
  c : ℕ
  D : ℕ
  L : ℕ
  B : ℕ
  U : ℕ
  keep : e.A ⊆ low
  agree : ∀ x ≤ e.P, x ∈ low → x ∈ e.A
  nextPoint : e.P+1 ∈ low
  oldBound : e.P < L
  bound : ∀ x ∈ low, x ≤ L
  cMem : c ∈ low
  ac : a ≤ c
  rc : R ≤ c
  sep : c+R < D
  heavy : 2*L < B
  holeGap : (h-1)*L+1 < B
  shiftBound : ∀ i : Fin (Tags.count R k), B+i.val*D+c+R < U
  holesBound : ∀ x ∈ Tags.holes a c R k D, x ≤ L
  after : e.R < U
  holes : ∀ x ∈ Tags.holes a c R k D, x ∉ low
  covered : ∀ n, e.P+e.R<n → n≤U+e.R → AtLeastReps (↑low) h n k

theorem lowBlock_nonempty {h k : ℕ} (e : Stage k) (a R : ℕ)
    (hh : 3 ≤ h) (ha : a ∈ e.A) : Nonempty (LowBlock h k e a R) := by
  let t := Tags.count R k
  let K := (2*R+1)+t*t
  let U₀ := e.P+1
  let Q := cleanThreshold h k K U₀ e.R
  let c := R + Q + e.P + 3
  let D := c + R + 1
  let F := Tags.holes a c R k D
  have hQ : Q = h*(U₀+(2*K+k)+2)+e.R := rfl
  have hP : e.P < c-R := by dsimp [c]; omega
  have hq : Q < c-R := by dsimp [c]; omega
  have hpu : e.P+1 < c-R := by dsimp [c]; omega
  have haP := e.bounded a ha
  have hca : a ≤ c := by dsimp [c]; omega
  have hcr : R ≤ c := by dsimp [c]; omega
  have hD : c+R < D := by dsimp [D]; omega
  have hF : ∀ x ∈ F, c-R ≤ x ∧ x ≤ c+R+t*D ∧ x ≠ c :=
    fun _ hx => Tags.bounds hx hca hcr hD
  let width := t*D+c+R+2+e.R+centerLoss h k K
  obtain ⟨L,B,hL,hw,hhB,hBh⟩ := gap_scale (h:=h) (by omega) (Q+c+R+t*D+e.P+5) width
  let U := B+t*D+c+R+1
  let A₀ := e.A ∪ (Finset.Icc U₀ L \ F)
  have keep : e.A ⊆ A₀ := Finset.subset_union_left
  have loc : ∀ x, U₀ ≤ x → x ≤ L → x ∉ F → x ∈ A₀ := fun x hx hxL hxF =>
    Finset.mem_union_right _ <| Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hxL⟩,hxF⟩
  have hxL : ∀ x ∈ A₀, x ≤ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · have := e.bounded x hx; omega
    · exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  have agree : ∀ x ≤ e.P, x ∈ A₀ → x ∈ e.A := by
    intro x hx hxe
    rcases Finset.mem_union.mp hxe with hx|hz
    · exact hx
    · have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz).1).1; dsimp [U₀] at this; omega
  have h2 := Nat.mul_le_mul_right L (show 2 ≤ h-1 by omega)
  have hB : 2*L<B := by omega
  have hU : e.R<U := by have := e.hR; dsimp [U]; omega
  refine ⟨⟨A₀,c,D,L,B,U,keep,agree,?_,by omega,hxL,?_,hca,hcr,hD,hB,by dsimp [width] at hhB; omega,?_,?_,hU,?_,?_⟩⟩
  · apply loc _ (by rfl) (by omega); intro hx; have := (hF _ hx).1; omega
  · apply loc _ (by dsimp [U₀]; omega) (by omega); intro hx; exact (hF _ hx).2.2 rfl
  · intro i
    have hi := Nat.mul_le_mul_right D (Nat.le_of_lt i.isLt)
    change i.val*D ≤ t*D at hi
    dsimp [U]; omega
  · intro x hx; have := (hF x hx).2.1; omega
  · intro x hx hxA
    rcases Finset.mem_union.mp hxA with ho|hn
    · have := e.bounded x ho; have := (hF x hx).1; omega
    · exact (Finset.mem_sdiff.mp hn).2 hx
  · intro n hn hnu
    let Z := e.A.filter (·≤e.R)
    apply intervalCoverage (A:=(↑A₀)) (U:=U₀) (L:=L) (K:=K) (R:=e.R) Z F (by omega) e.anchors (keep e.zero)
    · intro z hz
      exact ⟨(Finset.mem_filter.mp hz).2,keep (Finset.mem_filter.mp hz).1⟩
    · have := e.hR; dsimp [U₀]; omega
    · exact Tags.card_bound ..
    · intro x hx hxQ
      rw [← hQ] at hxQ
      apply loc x hx (by omega)
      intro hz; have := (hF x hz).1; omega
    · exact loc
    · dsimp [U₀]; omega
    · change n ≤ h*L-centerLoss h k K
      dsimp [U] at hnu; dsimp [width] at hBh
      omega

end MinimalBasis
