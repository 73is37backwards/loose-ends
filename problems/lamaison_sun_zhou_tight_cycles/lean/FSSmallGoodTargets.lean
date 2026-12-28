module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallCounting
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

theorem fsTargetBoundary_card {k M : ℕ} (_h : 40*M+1≤k) :
    ((Icc 1 k)\(Icc (20*M) (k-20*M))).card≤40*M := by
  let A := range (20*M)
  let B := Icc (k-20*M+1) k
  have H : (Icc 1 k)\(Icc (20*M) (k-20*M))⊆A∪B := by
    intro x hx
    obtain ⟨hxD,hxV⟩ := mem_sdiff.mp hx
    obtain ⟨_,hk⟩ := mem_Icc.mp hxD
    by_cases H : x<20*M
    · exact mem_union_left _ (mem_range.mpr H)
    · apply mem_union_right _
      apply mem_Icc.mpr
      refine ⟨?_,hk⟩
      by_contra! hbad
      exact hxV (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hcB : B.card≤20*M := by dsimp [B]; rw [Nat.card_Icc]; omega
  calc
    _ ≤ _ := card_le_card H
    _ ≤ A.card+B.card := card_union_le _ _
    _ ≤ _ := by dsimp [A]; rw [card_range]; omega

theorem fsRows_card {D : Finset ℕ} (row : ℕ→Finset ℕ) {b : ℕ}
    (hrow : ∀j∈D,(row j).card≤b) :
    (D.biUnion (fun j => (row j).image (Prod.mk j))).card≤D.card*b := by
  calc
    _ ≤ ∑ j∈D,((row j).image (Prod.mk j)).card := card_biUnion_le
    _ ≤ ∑ _j∈D,b := sum_le_sum (fun j hj => card_image_le.trans (hrow j hj))
    _ = _ := by simp

theorem fsSmallGoodTargets {n k M L d βf ζf : ℕ}
    (hd : 2≤d) (hM : 1≤M) (hkM : 40*M+1≤k)
    (_hβ : βf≤2*M) (hζ : ζf≤2*M) (hR : 2*L<n)
    (S E : Finset ℕ) (hE : E.card≤d+7)
    (H B : Bool→ℕ→ℕ)
    (hH : ∀ f, Set.InjOn (H f) (Icc (20*M) (k-20*M)))
    (hB : ∀ f, Set.InjOn (B f) (Icc (20*M) (k-20*M)))
    (hHlt : ∀ f j, j∈Icc (20*M) (k-20*M) → H f j<n)
    (hBlt : ∀ f j, j∈Icc (20*M) (k-20*M) → B f j<n) :
    ∃ Bad : Finset (ℕ×ℕ), Bad.card≤10000*k*(M+d*(L+S.card+1)) ∧
      ∀ j∈Icc 1 k, ∀ u∈Icc 1 k, (j,u)∉Bad →
        20*M≤j ∧ j+20*M≤k ∧ 20*M≤u ∧ u+20*M≤k ∧
        (j+20*M≤u ∨ u+20*M≤j) ∧
        j∉fsRankBall 10 S ∧ j+βf∉fsRankBall 10 S ∧
        u∉fsRankBall 10 S ∧ u-ζf∉fsRankBall 10 S ∧
        (∀ f, H f j∉fsManyCyclicBalls n (2*L) E ∧
          B f u∉fsManyCyclicBalls n (2*L) E ∧ H f j∉fsCyclicBall n (2*L) (B f u)) := by
  let D := Icc 1 k
  let V := Icc (20*M) (k-20*M)
  let Q := fsRankBall 10 S
  let F := fsManyCyclicBalls n (2*L) E
  let U0 := D\V
  let U1 := V.filter (fun j => j∈Q)
  let U2 := V.filter (fun j => j+βf∈Q)
  let U3 := V.filter (fun j => j-ζf∈Q)
  let UP := (univ : Finset Bool).biUnion (fun f =>
    (V.filter (fun j => H f j∈F))∪(V.filter (fun j => B f j∈F)))
  let U := U0∪U1∪U2∪U3∪UP
  let row := fun j : ℕ => Icc (j-20*M) (j+20*M) ∪
    (univ : Finset Bool).biUnion (fun f => V.filter (fun u => B f u∈fsCyclicBall n (2*L) (H f j)))
  let Bad := (U ×ˢ D)∪(D ×ˢ U)∪D.biUnion (fun j => (row j).image (Prod.mk j))
  have hD : D.card=k := by dsimp [D]; rw [Nat.card_Icc]; omega
  have hQ : Q.card≤21*S.card := by
    calc
      _ ≤ S.card*(2*10+1) := fsRankBall_card 10 S
      _ = _ := by ring
  have hF : F.card≤E.card*(4*L+2) := by
    have H := fsManyCyclicBalls_card n (2*L) E
    calc
      _ ≤ _ := H
      _ = _ := by ring
  have hu0 : U0.card≤40*M := fsTargetBoundary_card hkM
  have hu1 : U1.card≤Q.card := card_le_card (by intro j hj; exact (mem_filter.mp hj).2)
  have hu2 : U2.card≤Q.card := fsBadPreimage_card V Q _ (by
    intro x _ y _ he
    change x+βf=y+βf at he
    omega)
  have hu3 : U3.card≤Q.card := by
    apply fsBadPreimage_card V Q
    intro x hx y hy he
    have HX := (mem_Icc.mp hx).1
    have HY := (mem_Icc.mp hy).1
    change x-ζf=y-ζf at he
    omega
  have hup : UP.card≤4*F.card := by
    calc
      _ ≤ ∑ f∈(univ : Finset Bool),((V.filter (fun j => H f j∈F))∪
        (V.filter (fun j => B f j∈F))).card := card_biUnion_le
      _ ≤ ∑ _f∈(univ : Finset Bool),2*F.card := by
        apply sum_le_sum
        intro f _
        exact (card_union_le _ _).trans ((Nat.add_le_add (fsBadPreimage_card V F _ (hH f))
          (fsBadPreimage_card V F _ (hB f))).trans (by omega))
      _ = _ := by simp; omega
  have hU1 : U.card≤40*M+3*Q.card+4*F.card := by
    have h1 := card_union_le U0 U1
    have h2 := card_union_le (U0∪U1) U2
    have h3 := card_union_le (U0∪U1∪U2) U3
    have h4 := card_union_le (U0∪U1∪U2∪U3) UP
    change (U0∪U1∪U2∪U3∪UP).card≤40*M+3*Q.card+4*F.card
    omega
  let budget := M+d*(L+S.card+1)
  have hbU : U.card≤200*budget := by
    have hF2 : F.card≤5*d*(4*L+2) :=
      hF.trans (Nat.mul_le_mul_right _ (hE.trans (by omega)))
    have hds := Nat.mul_le_mul_right S.card (show 1≤d by omega)
    rw [Nat.one_mul] at hds
    dsimp [budget]
    nlinarith
  have hrow (j : ℕ) (_hj : j∈D) : (row j).card≤40*M+1+2*(4*L+2) := by
    have h1 : (Icc (j-20*M) (j+20*M)).card≤40*M+1 := by rw [Nat.card_Icc]; omega
    have h2 : ((univ : Finset Bool).biUnion (fun f =>
        V.filter (fun u => B f u∈fsCyclicBall n (2*L) (H f j)))).card≤2*(4*L+2) := by
      calc
        _ ≤ ∑ f∈(univ : Finset Bool),(V.filter (fun u=>B f u∈fsCyclicBall n (2*L) (H f j))).card :=
          card_biUnion_le
        _ ≤ ∑ _f∈(univ : Finset Bool),(4*L+2) := by
          apply sum_le_sum
          intro f _
          exact (fsBadPreimage_card V _ _ (hB f)).trans
            ((fsCyclicBall_card n (2*L) (H f j)).trans (by omega))
        _ = _ := by simp
    exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hrowB (j : ℕ) (hj : j∈D) : (row j).card≤50*budget := by
    have H := hrow j hj
    have H1 := Nat.mul_le_mul_right (L+S.card+1) (show 1≤d by omega)
    dsimp [budget]
    simp only [one_mul] at H1
    omega
  have hBad : Bad.card≤10000*k*budget := by
    have h1 := card_union_le (U ×ˢ D) (D ×ˢ U)
    have h2 := card_union_le ((U ×ˢ D)∪(D ×ˢ U)) (D.biUnion (fun j => (row j).image (Prod.mk j)))
    rw [card_product,card_product,hD] at h1
    have Hrow := fsRows_card row hrowB
    rw [hD] at Hrow
    have hU2 := Nat.mul_le_mul_right k hbU
    have hU3 := Nat.mul_le_mul_left k hbU
    change Bad.card≤10000*k*budget
    nlinarith
  refine ⟨Bad,hBad,?_⟩
  intro j hj u hu hgood
  have hjU : j∉U := fun hjU => hgood (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hjU,hu⟩)))
  have huU : u∉U := fun huU => hgood (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hj,huU⟩)))
  have jV : j∈V := by
    by_contra H
    exact hjU (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hj,H⟩)))))
  have uV : u∈V := by
    by_contra H
    exact huU (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hu,H⟩)))))
  have jrow : u∉row j := fun H => hgood (mem_union_right _ (mem_biUnion.mpr
    ⟨j,hj,mem_image.mpr ⟨u,H,rfl⟩⟩))
  obtain ⟨hjlo,hjhi⟩ := mem_Icc.mp jV
  obtain ⟨hulo,huhi⟩ := mem_Icc.mp uV
  refine ⟨hjlo,by omega,hulo,by omega,?_,?_,?_,?_,?_,?_⟩
  · by_contra! H
    exact jrow (mem_union_left _ (mem_Icc.mpr ⟨by omega,by omega⟩))
  · intro hm
    exact hjU (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨jV,hm⟩)))))
  · intro hm
    exact hjU (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨jV,hm⟩))))
  · intro hm
    exact huU (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨uV,hm⟩)))))
  · intro hm
    exact huU (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨uV,hm⟩)))
  · intro f
    refine ⟨?_,?_,?_⟩
    · intro hm
      exact hjU (mem_union_right _ (mem_biUnion.mpr ⟨f,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨jV,hm⟩)⟩))
    · intro hm
      exact huU (mem_union_right _ (mem_biUnion.mpr ⟨f,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨uV,hm⟩)⟩))
    · intro hm
      exact jrow (mem_union_right _ (mem_biUnion.mpr
        ⟨f,mem_univ _,mem_filter.mpr ⟨uV,fsCyclicBall_symm hR (hBlt f u uV) (hHlt f j jV) hm⟩⟩))
end LSZTightCycles.ShortCycle
