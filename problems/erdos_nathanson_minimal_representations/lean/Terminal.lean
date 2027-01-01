module
public import problems.erdos_nathanson_minimal_representations.lean.Stage
public import problems.erdos_nathanson_minimal_representations.lean.Coverage
public import problems.erdos_nathanson_minimal_representations.lean.TagData
public import problems.erdos_nathanson_minimal_representations.lean.Witness
@[expose] public section
namespace MinimalBasis

/-- Close a completed residual construction. Fill one last long interval, then
append only the complementary tags above it; every representation of the
new witness must pass through a previously forced residual. -/
theorem finishTerminal
    {s k : ℕ} (e : Stage k) {a R U : ℕ} (S : Finset ℕ)
    (w : Fin (Tags.count R k) → ℕ) (data : Fin (Tags.count R k) → Multiset ℕ)
    (hs : 2 ≤ s+1) (hR : R = nextBuffer (s+1) k e.P)
    (bound : ∀ x ∈ S, x < U) (old : e.A ⊆ S) (anchor : e.P+1 ∈ S)
    (agree : ∀ x ≤ e.P, x ∈ S → x ∈ e.A)
    (cov : ∀ n, e.P+e.R < n → n ≤ U+e.R → AtLeastReps (↑S) (s+1) n k)
    (wb : ∀ i, w i < U) (wi : Function.Injective w)
    (datacard : ∀ i, (data i).card = s)
    (bal : ∀ i, (data i).sum+R = w i+Tags.row i)
    (datamem : ∀ i x, x ∈ data i → x ∈ S)
    (forced : ∀ i, Witness.Forces (↑S) s (w i) a) :
    ∃ f : Stage (k+1), Extension (s+1) k e a f := by
  classical
  let h := s+1
  let C := h*(U+k+2)+e.R
  let L := C + U + R + e.P + e.R + 2
  let N := h*L+1
  let T (i : Fin (Tags.count R k)) := N-w i
  let Q := Finset.univ.image T
  let B := (S ∪ Finset.Icc U L) ∪ Q
  let Z := e.A.filter (· ≤ e.R)
  have h2 : 2 ≤ h := hs
  have Psmall : e.P+1 < U := bound _ anchor
  have RU : e.R < U := lt_of_le_of_lt e.hR (by omega)
  have cL : C ≤ L := by dsimp [L]; omega
  have uL : U < L := by dsimp [L]; omega
  have rL : R < L := by dsimp [L]; omega
  have pL : e.P + e.R < L := by dsimp [L]; omega
  have big := Nat.mul_le_mul_right L h2
  have hN : 2*L < N := by dsimp only [N]; omega
  have tmax (i) : L < T i := by have := wb i; dsimp [T]; omega
  have tbal (i) : T i + w i = N := by have := wb i; dsimp [T]; omega
  have tN (i) : T i ≤ N := by dsimp [T]; omega
  have oldB : S ⊆ B := fun _ hx ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have olde : e.A ⊆ B := old.trans oldB
  have inside {x} (hx : U ≤ x) (hx' : x ≤ L) : x ∈ B := by
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hx,hx'⟩))
  have inTag (i) : T i ∈ B := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have splitB {x} (hx : x ∈ B) : x ∈ S ∨ (U ≤ x ∧ x ≤ L) ∨ ∃ i, T i = x := by
    rcases Finset.mem_union.mp hx with hx|hx
    · rcases Finset.mem_union.mp hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (Finset.mem_Icc.mp hx))
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact Or.inr (Or.inr ⟨i,hi⟩)
  have reflect {x} (hx : x ∈ B) (hxu : x < U) : x ∈ S := by
    rcases splitB hx with ho|hi|⟨i,rfl⟩
    · exact ho
    · omega
    · have := tmax i; omega
  have zcard : k ≤ Z.card := e.anchors
  have zmem : ∀ z ∈ Z, z ≤ e.R ∧ z ∈ (↑B : Set ℕ) := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact ⟨h2,olde h1⟩
  have hbuf : e.P < R := hR ▸ prior_lt_nextBuffer _ _ _
  have hloss : centerLoss h k 0 < R := hR ▸ centerLoss_lt_nextBuffer _ _ _
  have newA : k+1 ≤ (B.filter (· ≤ R)).card := by
    have notz : e.P+1 ∉ Z := by
      intro hx
      have hyp := e.bounded _ (Finset.mem_filter.mp hx).1
      omega
    have hsub : insert (e.P+1) Z ⊆ B.filter (· ≤ R) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact Finset.mem_filter.mpr ⟨oldB anchor,by omega⟩
      · have hb := zmem x hx
        have := e.hR
        exact Finset.mem_filter.mpr ⟨hb.2,by omega⟩
    have ht := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem notz] at ht
    omega
  let f : Stage (k+1) := {
    A := B
    P := N
    R := R
    bounded := by
      intro x hx
      rcases splitB hx with ho|hi|⟨i,rfl⟩
      · have := bound x ho; omega
      · omega
      · exact tN i
    hR := by omega
    zero := olde e.zero
    anchors := newA }
  refine ⟨f, ?_⟩
  constructor
  · change e.P+e.R < N
    omega
  · intro x hx hxb
    exact agree x hx (reflect hxb (by omega))
  · exact olde
  · intro n hn hnf
    change n ≤ N+R at hnf
    change AtLeastReps (↑B) (s+1) n k
    by_cases hfirst : n ≤ U+e.R
    · exact (cov n hn hfirst).mono oldB
    by_cases hbody : n ≤ h*L-centerLoss h k 0
    · apply intervalCoverage (A := (↑B : Set ℕ)) (K := 0) (U := U) (L := L) Z ∅ hs zcard
        (olde e.zero) zmem RU (by simp)
      · intro x hx hx'
        exact inside hx ((show x ≤ C from by simpa [C,h] using hx').trans cL)
      · intro x hx hx' _
        exact inside hx hx'
      · omega
      · simpa only [centerLoss,h] using hbody
    have hlow : N ≤ n+R := by dsimp [N]; omega
    let d : Fin (2*R+1) := ⟨n+R-N,by omega⟩
    have hd : n + R = N+d.val := by dsimp [d]; omega
    let choose (i : Fin k) := Tags.enc R k (d,i)
    have hrow (i) : Tags.row (choose i) = d.val := Tags.row_enc d i
    have cInj : Function.Injective choose := by
      intro i j eq
      exact congrArg Prod.snd ((Tags.enc R k).injective eq)
    have tinj : Function.Injective T := Witness.complements_injective tbal wi
    apply Witness.count_slots (A:= (↑B : Set ℕ)) (h:=s) (fun i ↦ T (choose i))
      (fun i ↦ data (choose i)) (tinj.comp cInj)
    · intro i x hx
      have hxs := bound x (datamem _ _ hx)
      have := tmax (choose i)
      omega
    · intro i; exact inTag _
    · intro i
      have he := bal (choose i)
      have ht := tbal (choose i)
      rw [hrow] at he
      refine ⟨datacard _,by omega, fun x hx ↦ oldB (datamem _ x hx)⟩
    · intro i
      have he := bal (choose i)
      have ht := tbal (choose i)
      rw [hrow] at he
      omega
  · change Witness.Forces (↑B) (s+1) N a
    apply Witness.outer T w (show (s+1)*L < N by dsimp [N,h]; omega) _ tbal
    · intro i m hm
      apply forced i m
      refine ⟨hm.1, hm.2.1, ?_⟩
      intro x hx
      exact reflect (hm.2.2 x hx) (lt_of_le_of_lt (rep_mem_le hm hx) (wb i))
    · intro x hx hxl _
      rcases splitB hx with ho|hi|hi
      · have := bound x ho
        omega
      · omega
      · exact hi

end MinimalBasis
