module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSNeutralPhase
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

def fsLengthRank (K N k : ℕ) (rev : Bool) (x : ℕ) : ℕ :=
  if rev then k-x*K/N else x*K/N

def fsFloorTag (K N : ℕ) (x : ℕ) : ℕ :=
  if K≤x*K%N then 1 else 0

def fsLengthEncode (K N k : ℕ) (rev : Bool) (x : ℕ) : ℕ :=
  2*fsLengthRank K N k rev x+fsFloorTag K N x

theorem fsLengthRank_le {K N k x : ℕ} (hN : 0<N) (hx : x<N) (hk : K≤k) :
    x*K/N≤k := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hN).2
    (show x*K<(k+1)*N from by
      calc
        x*K ≤ x*k := Nat.mul_le_mul_left _ hk
        _ ≤ N*k := Nat.mul_le_mul_right _ hx.le
        _ < (k+1)*N := by rw [Nat.succ_mul,Nat.mul_comm N k]; omega)

theorem fsLengthEncode_injOn {K N k : ℕ} (_hK : K<N) (hNK : N<2*K)
    (hk : K≤k) (rev : Bool) : Set.InjOn (fsLengthEncode K N k rev) (Set.Iio N) := by
  intro x hx y hy he
  have hxN : x<N := hx
  have hyN : y<N := hy
  have hN : 0<N := by omega
  have h0 := Nat.mod_lt (x*K) hN
  have h1 := Nat.mod_lt (y*K) hN
  have hxdiv := Nat.div_add_mod (x*K) N
  have hydiv := Nat.div_add_mod (y*K) N
  have hxq := fsLengthRank_le hN hxN hk
  have hyq := fsLengthRank_le hN hyN hk
  have htagx : fsFloorTag K N x≤1 := by unfold fsFloorTag; split_ifs <;> omega
  have htagy : fsFloorTag K N y≤1 := by unfold fsFloorTag; split_ifs <;> omega
  unfold fsLengthEncode at he
  have hr : fsLengthRank K N k rev x=fsLengthRank K N k rev y := by omega
  have ht : fsFloorTag K N x=fsFloorTag K N y := by omega
  have hq : x*K/N=y*K/N := by
    cases rev <;> simp [fsLengthRank] at hr <;> omega
  rw [hq] at hxdiv
  by_contra! hne
  rcases lt_or_gt_of_ne hne with H|H
  · have H' := Nat.mul_le_mul_right K (Nat.succ_le_of_lt H)
    -- succ on the left of the product
    rw [Nat.succ_mul] at H'
    unfold fsFloorTag at ht
    split_ifs at ht <;> omega
  · have H' := Nat.mul_le_mul_right K (Nat.succ_le_of_lt H)
    rw [Nat.succ_mul] at H'
    unfold fsFloorTag at ht
    split_ifs at ht <;> omega

theorem fsChooseActiveLength {N K M k L R : ℕ} (hK : K<N) (hNK : N<2*K)
    (hM : 2*M<N) (hk : K≤k) (E S : Finset ℕ) (f : ℕ→ℕ)
    (hf : Set.InjOn f (Icc M (2*M))) (rev : Bool) (n : ℕ)
    (hsize : E.card*(2*(2*L+1))+2*S.card*(2*R+1)<M+1) :
    ∃ x∈Icc M (2*M),
      (∀ e∈E, f x∉fsCyclicBall n (2*L) e) ∧
      fsLengthRank K N k rev x∉fsRankBall R S := by
  let D := Icc M (2*M)
  let B := fsManyCyclicBalls n (2*L) E
  let H := fsRankBall R S
  let bad1 := D.filter (fun x => f x∈B)
  let bad2 := D.filter (fun x => fsLengthRank K N k rev x∈H)
  have hcD : D.card=M+1 := by
    dsimp [D]
    rw [Nat.card_Icc]
    omega
  have hcard1 : bad1.card≤E.card*(2*(2*L+1)) :=
    (fsBadPreimage_card D B f hf).trans (fsManyCyclicBalls_card n (2*L) E)
  have hg : Set.InjOn (fsLengthEncode K N k rev) D := by
    intro x hx y hy he
    exact fsLengthEncode_injOn hK hNK hk rev
      (show x<N from (mem_Icc.mp hx).2.trans_lt hM)
      (show y<N from (mem_Icc.mp hy).2.trans_lt hM) he
  have htag : ∀ t∈D, fsLengthEncode K N k rev t=2*fsLengthRank K N k rev t ∨
      fsLengthEncode K N k rev t=2*fsLengthRank K N k rev t+1 := by
    intro t _
    unfold fsLengthEncode fsFloorTag
    split_ifs <;> simp
  have hcard2 : bad2.card≤2*S.card*(2*R+1) := by
    calc
      _ ≤ 2*H.card := fsBadPreimage_two D H _ _ hg htag
      _ ≤ 2*(S.card*(2*R+1)) := Nat.mul_le_mul_left _ (fsRankBall_card R S)
      _ = _ := by ring
  have hn : ¬ D⊆bad1∪bad2 := by
    intro h
    have := (card_le_card h).trans ((card_union_le bad1 bad2).trans (Nat.add_le_add hcard1 hcard2))
    omega
  obtain ⟨x,hx,hgood⟩ := Finset.not_subset.mp hn
  refine ⟨x,hx,?_,?_⟩
  · intro e he hm
    exact hgood (mem_union_left _ (mem_filter.mpr ⟨hx,mem_biUnion.mpr ⟨e,he,hm⟩⟩))
  · intro hm
    exact hgood (mem_union_right _ (mem_filter.mpr ⟨hx,hm⟩))

end LSZTightCycles.ShortCycle
