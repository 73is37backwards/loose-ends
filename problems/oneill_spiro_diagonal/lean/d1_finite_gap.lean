module

public import problems.oneill_spiro_diagonal.lean.anchor
public import problems.oneill_spiro_diagonal.lean.normalize
public import problems.oneill_spiro_diagonal.lean.mixed

/-! Combining all counting inequalities into a finite lower bound for D₁. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical

private theorem host_chord_card (n : ℕ) (hn : 3≤n) :
    ((Host (Fin n)).card : ℝ)= n*(n-1)*(n-2)/6 ∧
    ((Chords (univ : Finset (Fin n))).card : ℝ)= n*(n-1)/2 := by
  classical
  have two := Nat.descFactorial_eq_factorial_mul_choose n 2
  have three := Nat.descFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.descFactorial_succ,Nat.factorial] at two three
  have hn1 : 1≤n := by omega
  have hn2 : 2≤n := by omega
  have te := congrArg (fun x : ℕ => (x:ℝ)) two
  have th := congrArg (fun x : ℕ => (x:ℝ)) three
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn1,Nat.cast_sub hn2,Nat.cast_one] at te th
  simp only [Host,Chords,card_powersetCard,card_univ,Fintype.card_fin]
  constructor <;> nlinarith only [te,th]

theorem finite_gap_from_mixing {n : ℕ} (hn : 10^12≤n) (H : Finset (Finset (Fin n)))
    (hs : D1Saturated H)
    (mixed : (∑ e∈Chords (univ : Finset (Fin n)), ((Chords univ).filter fun f =>
      ChordCross e f ∧ decide (Active H e) ≠ decide (Active H f)).card) ≤
      2*n*(Bad H).card) :
    (1/6+1/1000000000000 : ℝ)*n^2 < H.card := by
  classical
  have hn' : 0<n := by omega
  let : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  let C := Chords (univ : Finset (Fin n))
  let A := (Shadow H).filter (LongChord (n/100))
  let U := (Inactive H).filter (LongChord (n/100))
  let S := C.filter fun p => ¬LongChord (n/100) p
  let B := (Bad H).card
  let I := (Inactive H).card
  let q := n/300
  let tag := fun p : Finset (Fin n) => decide (Active H p)
  have ss : Shadow H ⊆ C := filter_subset _ _
  have is : Inactive H ⊆ C := filter_subset _ _
  have aC : A ⊆ C := (filter_subset _ _).trans ss
  have uC : U ⊆ C := (filter_subset _ _).trans is
  have sv : S.card ≤ n*(n/100+1) := short_chord_count hn' (n/100)
  have shadow (F : Finset (Finset (Fin n))) (hF : F ⊆ C) :
      F.card ≤ (F.filter (LongChord (n/100))).card+S.card := by
    have sub : F.filter (fun t => ¬ LongChord (n/100) t) ⊆ S := filter_subset_filter _ hF
    have cut := card_filter_add_card_filter_not (s:=F) (LongChord (n/100))
    have := card_le_card sub
    omega
  have shA : (Shadow H).card ≤ A.card + n*(n/100+1) :=
    (shadow _ ss).trans (Nat.add_le_add_left sv _)
  have shU : I ≤ U.card + n*(n/100+1) :=
    (shadow _ is).trans (Nat.add_le_add_left sv _)
  have lower := lower_and_bad H hs
  have size := host_le_shadow_mul H hs
  simp only [Fintype.card_fin] at lower size
  have natAct : (Host (Fin n)).card ≤ (A.card+n*(n/100+1))*n :=
    size.trans (Nat.mul_le_mul_right _ shA)
  have hp := mixed_two_step C A U aC uC tag
    (fun p hp => by simpa [tag] using (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun p hp => by simpa [tag] using (mem_filter.mp (mem_filter.mp hp).1).2)
    ChordCross (q*q)
    (fun a ha u hu => concrete_long_common hn (mem_filter.mp ha).2 (mem_filter.mp hu).2)
  have path : A.card*U.card*(q*q) ≤ (A.card+U.card)*(2*n*B) :=
    hp.trans (Nat.mul_le_mul_left _ mixed)
  obtain ⟨b,hb⟩ := choose_anchor H
  have kbd := except_card H b
  simp only [Fintype.card_fin] at hb kbd
  let K := (exceptPairs H b).card
  let R := repeatCharge H
  have anchor : n*K ≤ n^2+3*n*I+3*B := by
    have h := Nat.mul_le_mul_left n kbd
    dsimp [K,I,B] at *
    nlinarith only [h,hb]
  have rep := repeat_identity H hs.1
  have cover := covered_by_hits H hs b
  change R+C.card=3*H.card+I at rep
  change H.card≤K+R at cover
  obtain ⟨ct,cp⟩ := host_chord_card n (by omega)
  change (C.card:ℝ)=_ at cp
  have hdiv : ((n/100:ℕ):ℝ) ≤ n/100 := by
    have dv : (n/100)*100≤n := Nat.div_mul_le_self _ _
    have cast : ((n/100:ℕ):ℝ)*100 ≤ n := by exact_mod_cast dv
    linarith
  have sub3 : ((n-3 : ℕ):ℝ) = (n:ℝ)-3 := by push_cast [Nat.cast_sub (show 3≤n by omega)]; rfl
  have lo : ((Host (Fin n)).card:ℝ) ≤ ((n:ℝ)-3)*H.card+H.card := by
    rw [←sub3]
    have tmp := lower.1
    exact_mod_cast (show (Host (Fin n)).card ≤ (n-3)*H.card+H.card from tmp)
  have ba : ((Bad H).card:ℝ)+((Host (Fin n)).card:ℝ) ≤ ((n:ℝ)-3)*H.card+2*H.card := by
    rw [←sub3]; exact_mod_cast lower.2
  have qmin : (n:ℝ)/400 ≤ (q:ℝ) := by
    have v : n≤400*q := by dsimp [q]; omega
    have w : (n:ℝ)≤400*q := by exact_mod_cast v
    linarith
  have squared : ((n:ℝ)/400)^2 ≤ (q:ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) qmin 2
  have sz : (A.card:ℝ)+(U.card:ℝ) ≤ (n:ℝ)^2 := by
    have aa : (A.card:ℝ) ≤ C.card := by exact_mod_cast card_le_card aC
    have uu : (U.card:ℝ) ≤ C.card := by exact_mod_cast card_le_card uC
    nlinarith only [aa,uu,cp,Nat.cast_nonneg (α:=ℝ) n]
  apply finite_gap_counts (n:ℝ) (H.card:ℝ) B A.card U.card I K R
    (by exact_mod_cast hn) (by positivity) (by positivity)
  · nlinarith only [lo,ct]
  · nlinarith only [ba,ct]
  · rw [←ct]
    calc
      _ ≤ ((A.card:ℝ)+n*((n/100:ℕ)+1))*n := by exact_mod_cast natAct
      _ ≤ _ := by gcongr
  · have po : (A.card:ℝ)*U.card*((q:ℝ)*q) ≤ (A.card+U.card)*(2*(n:ℝ)*B) := by
      exact_mod_cast path
    have lhs := mul_le_mul_of_nonneg_left squared (by positivity : 0≤(A.card:ℝ)*U.card)
    have rhs := mul_le_mul_of_nonneg_right sz (by positivity : 0≤2*(n:ℝ)*B)
    nlinarith only [lhs,po,rhs]
  · calc
      (I:ℝ) ≤ (n:ℝ)*((n/100:ℕ)+1)+U.card := by exact_mod_cast (show I≤n*(n/100+1)+U.card by omega)
      _ ≤ _ := by gcongr
  · exact_mod_cast anchor
  · rw [←cp]; exact_mod_cast rep
  · exact_mod_cast cover

end ConvexDiagonal
