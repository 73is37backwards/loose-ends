module
public import problems.erdos_nathanson_minimal_representations.lean.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section
namespace MinimalBasis

private def anchorTuple (h n z : ℕ) : Multiset ℕ :=
  (n - z) ::ₘ z ::ₘ Multiset.replicate (h - 2) 0

/-- Distinct small anchors give distinct unordered representations with a large complement. -/
theorem anchorCoverage {A : Set ℕ} {h n k R : ℕ} (Z : Finset ℕ)
    (hh : 2 ≤ h) (hk : k ≤ Z.card) (h0 : 0 ∈ A)
    (hZ : ∀ z ∈ Z, z ≤ R ∧ z ∈ A ∧ R < n - z ∧ n - z ∈ A) :
    AtLeastReps A h n k := by
  classical
  have inj : Set.InjOn (anchorTuple h n) Z := by
    intro x hx y hy he
    obtain ⟨hxR, _, hRx, _⟩ := hZ x hx
    obtain ⟨hyR, _, hRy, _⟩ := hZ y hy
    have hm : n - x ∈ anchorTuple h n y := he ▸ Multiset.mem_cons_self _ _
    simp only [anchorTuple, Multiset.mem_cons, Multiset.mem_replicate] at hm
    omega
  refine ⟨Z.image (anchorTuple h n), ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn inj]
  · intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hzR, hzA, hRz, hc⟩ := hZ z hz
    refine ⟨?_, ?_, ?_⟩
    · simp [anchorTuple]; omega
    · simp [anchorTuple]; omega
    · intro x hx
      simp only [anchorTuple, Multiset.mem_cons, Multiset.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩
      · exact hc
      · exact hzA
      · exact h0

/-- A terminal clean interval supplies the complements of all the small anchors. -/
theorem cleanAnchorCoverage {A : Set ℕ} {h n k R U L : ℕ} (Z : Finset ℕ)
    (hh : 2 ≤ h) (hk : k ≤ Z.card) (h0 : 0 ∈ A)
    (hZ : ∀ z ∈ Z, z ≤ R ∧ z ∈ A)
    (hstart : U + R ≤ n) (hsep : 2 * R < n) (hend : n ≤ L)
    (hclean : ∀ x, U ≤ x → x ≤ L → x ∈ A) :
    AtLeastReps A h n k := by
  apply anchorCoverage Z hh hk h0
  intro z hz
  obtain ⟨hl, hm⟩ := hZ z hz
  exact ⟨hl, hm, by omega, hclean _ (by omega) (by omega)⟩

private def small (q j : ℕ) := q - j
private def large (h q r j : ℕ) := q + (h - 1) * j + r
private def centerTuple (h q r j : ℕ) : Multiset ℕ :=
  (large h q r j) ::ₘ Multiset.replicate (h - 1) (small q j)

private theorem filter_card_bound (J F : Finset ℕ) (f : ℕ → ℕ) (hi : Set.InjOn f J) :
    (J.filter (fun j ↦ f j ∈ F)).card ≤ F.card := by
  let S := J.filter (fun j ↦ f j ∈ F)
  have hj : Set.InjOn f S := fun _ hx _ hy ↦ hi (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  have hs : S.image f ⊆ F := by
    intro x hx
    obtain ⟨j, hmem, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hmem).2
  exact (Finset.card_image_of_injOn hj).symm.le.trans (Finset.card_le_card hs)

/-- In an interval with at most K holes, every admissible center has k unordered
representations; each hole excludes at most one left and one right endpoint. -/
theorem centeredCoverage {A : Set ℕ} {h q r k K U L : ℕ} (F : Finset ℕ)
    (hh : 2 ≤ h) (hF : F.card ≤ K)
    (hlo : U + (2 * K + k) ≤ q)
    (hhi : q + (h - 1) * (2 * K + k) + r ≤ L)
    (hfill : ∀ x, U ≤ x → x ≤ L → x ∉ F → x ∈ A) :
    AtLeastReps A h (h*q+r) k := by
  classical
  let m := 2*K+k
  let J := Finset.Icc 1 m
  have jbound {j} (hj : j ∈ J) : 1 ≤ j ∧ j ≤ m := Finset.mem_Icc.mp hj
  have hqm : m ≤ q := by dsimp [m]; omega
  have hpos : 0 < h-1 := by omega
  have lsInj : Set.InjOn (small q) J := by
    intro i hi j hj he
    have := (jbound hi).2
    have := (jbound hj).2
    unfold small at he
    omega
  have lgInj : Function.Injective (large h q r) := by
    intro i j he
    unfold large at he
    exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
  let B₁ := J.filter (fun j ↦ small q j ∈ F)
  let B₂ := J.filter (fun j ↦ large h q r j ∈ F)
  let G := J \ (B₁ ∪ B₂)
  have hb₁ : B₁.card ≤ F.card := filter_card_bound J F _ lsInj
  have hb₂ : B₂.card ≤ F.card := filter_card_bound J F _ lgInj.injOn
  have hgCard : k ≤ G.card := by
    have hb := Finset.card_union_le B₁ B₂
    have hs := Finset.le_card_sdiff (B₁ ∪ B₂) J
    have hj : J.card = m := by simp [J, Nat.card_Icc]
    dsimp only [G]
    dsimp only [m] at hj
    omega
  have good {j} (hj : j ∈ G) :
      j ∈ J ∧ small q j ∉ F ∧ large h q r j ∉ F := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
    refine ⟨h1, fun hs ↦ h2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hs⟩)),
      fun hl ↦ h2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hl⟩))⟩
  have ranges {j} (hj : j ∈ J) : U ≤ small q j ∧ small q j < q ∧
      q ≤ large h q r j ∧ large h q r j ≤ L := by
    obtain ⟨hj1, hjm⟩ := jbound hj
    have hp := Nat.mul_le_mul_left (h-1) hjm
    dsimp only [m] at hjm hp
    dsimp [small, large]
    omega
  have hi : Set.InjOn (centerTuple h q r) G := by
    intro i hi j hj he
    have hiQ := (ranges (good hi).1).2.2.1
    have hjQ := (ranges (good hj).1).2.1
    have hm : large h q r i ∈ centerTuple h q r j := he ▸ Multiset.mem_cons_self _ _
    simp only [centerTuple, Multiset.mem_cons, Multiset.mem_replicate] at hm
    exact lgInj (by omega)
  refine ⟨G.image (centerTuple h q r), ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hi]
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hjJ, hsF, hlF⟩ := good hj
    obtain ⟨hUs, hsq, hql, hlL⟩ := ranges hjJ
    have hjq := (jbound hjJ).2.trans hqm
    refine ⟨?_, ?_, ?_⟩
    · simp [centerTuple]; omega
    · simp only [centerTuple, large, small, Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul]
      have hA : q-j+j=q := Nat.sub_add_cancel hjq
      have hB : h-1+1=h := by omega
      calc
        q+(h-1)*j+r+(h-1)*(q-j) = ((h-1)*((q-j)+j)+q)+r := by ring
        _ = ((h-1)+1)*q+r := by rw [hA, Nat.add_mul, Nat.one_mul]
        _ = _ := by rw [hB]
    · intro x hx
      simp only [centerTuple, Multiset.mem_cons, Multiset.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩
      · exact hfill _ (by omega) hlL hlF
      · exact hfill _ hUs (by omega) hsF

/-- Coverage continuously from the anchors to near the top hL, including the
transition from the clean start of the interval to its perforated body. -/
theorem intervalCoverage {A : Set ℕ} {h k K U L R n : ℕ} (Z F : Finset ℕ)
    (hh : 2 ≤ h) (hk : k ≤ Z.card) (h0 : 0 ∈ A)
    (hZ : ∀ z ∈ Z, z ≤ R ∧ z ∈ A) (hRU : R < U) (hF : F.card ≤ K)
    (clean : ∀ x, U ≤ x → x ≤ h*(U+(2*K+k)+2)+R → x ∈ A)
    (fill : ∀ x, U ≤ x → x ≤ L → x ∉ F → x ∈ A)
    (hnlo : U+R ≤ n) (hnhi : n ≤ h*L-h*((h-1)*(2*K+k)+h)) :
    AtLeastReps A h n k := by
  by_cases hn : n ≤ h*(U+(2*K+k)+2)+R
  · exact cleanAnchorCoverage Z hh hk h0 hZ hnlo (by omega) hn clean
  · have hh0 : 0 < h := by omega
    let J := 2*K+k
    have hu : U+J ≤ n/h := by
      apply (Nat.le_div_iff_mul_le hh0).mpr
      rw [Nat.mul_comm]
      dsimp [J]
      have hmono := Nat.mul_le_mul_left h (show U+(2*K+k) ≤ U+(2*K+k)+2 from by omega)
      omega
    have ht : h*(n/h)+n%h = n := Nat.div_add_mod n h
    have hr : n%h < h := Nat.mod_lt _ hh0
    have hb : n+h*((h-1)*J+h) ≤ h*L := by dsimp [J]; omega
    have hb' : (n/h)+((h-1)*J+h) ≤ L := by
      apply Nat.le_of_mul_le_mul_left _ hh0
      rw [Nat.mul_add]
      omega
    rw [← ht]
    exact centeredCoverage F hh hF hu (by dsimp only [J] at hb'; omega) fill


end MinimalBasis
