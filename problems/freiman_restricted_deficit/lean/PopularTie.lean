module

public import problems.freiman_restricted_deficit.lean.PopularMain

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

lemma reps_intBox_top_iff (N : ℤ) (hN:3≤N) (d : ℕ) (s : ℤ) :
    reps (intBox N d) s=((2*N-2).toNat)^d ↔ s∈topSums N d := by
  constructor
  · intro h
    have hpos : 0<reps (intBox N d) s := by rw [h]; exact Nat.pow_pos (by omega)
    obtain ⟨a,ha⟩ := card_pos.mp hpos
    obtain ⟨ha,hb⟩ := mem_fiber.mp ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,hycode⟩ := mem_image.mp hb
    have hs : s=code N (fun i=>x i+y i) := by rw [code_add,hycode]; ring
    rw [hs,reps_intBox N hN d _ (by intro i; have X:=vec_bounds hx i; have Y:=vec_bounds hy i; omega)] at h
    have htop (i : Fin d) : reps (punctured N) (x i+y i)=(2*N-2).toNat := by
      by_contra hne
      have hposj (j : Fin d) : 0<reps (punctured N) (x j+y j) := by
        exact (positive_reps_iff _ _).mpr ⟨x j,mem_vecBox.mp hx j,y j,mem_vecBox.mp hy j,rfl⟩
      have hle (j : Fin d) : reps (punctured N) (x j+y j)≤(2*N-2).toNat := reps_le N _ hN
      have hlt : reps (punctured N) (x i+y i)<(2*N-2).toNat := lt_of_le_of_ne (hle i) hne
      have H := prod_lt_prod₀ (s:=(univ : Finset (Fin d))) (f:=fun i=>reps (punctured N) (x i+y i))
        (g:=fun _=>(2*N-2).toNat) (fun j _=>hposj j) (fun j _=>hle j) ⟨i,mem_univ _,hlt⟩
      simp only [prod_const,card_univ,Fintype.card_fin] at H
      exact (lt_irrefl _ (h ▸ H))
    let v : Fin d→Bool := fun i=>decide (x i+y i=0)
    have hv : centerVec v=(fun i=>x i+y i) := by
      funext i
      rcases (top_exact N _ hN).mp (htop i) with hzero | hone
      · simp [centerVec,v,hzero]
      · simp [centerVec,v,hone]
    rw [hs,←hv]
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  · exact reps_topSums N hN d

/-- A padded box has exactly 2^d tied most-popular sums; every choice
of up to 2^d most popular sums yields the same number of differences. -/
theorem popular_box_all_ties (N : ℤ) (hN : 3≤N) (d n : ℕ) (hd : 0<d)
    (hn : ((2*N-1).toNat)^d≤n) :
    ∃ A : Finset ℤ, A.card=n ∧
      (∀ s, reps A s≤((2*N-2).toNat)^d) ∧
      (∀ s, reps A s=((2*N-2).toNat)^d ↔ s∈topSums N d) ∧
      (∀ S : Finset ℤ, S.card≤2^d → IsPopular A S →
        (fullDiff A S).card=S.card*((2*N-2).toNat)^d) := by
  let B:=intBox N d
  let k:=((2*N-2).toNat)^d
  have hk : 2<k := by
    calc
      2<(2*N-2).toNat := by omega
      _ = ((2*N-2).toNat)^1 := by simp
      _ ≤ ((2*N-2).toNat)^d := Nat.pow_le_pow_right (by omega) hd
  have hn' : B.card≤n := by simpa [B,card_intBox N hN d] using hn
  obtain ⟨A,hAB,hAc,hApos,hAzero⟩ := pad_exact B (n-B.card)
  have he (s : ℤ) (hs : 0<reps B s) : reps A s=reps B s :=
    congrArg Finset.card (hApos s hs)
  have hbound (s : ℤ) : reps A s≤k := by
    by_cases h : 0<reps B s
    · rw [he s h]; exact reps_intBox_le N hN d s
    · exact (hAzero s (by omega)).trans hk.le
  have hiff (s : ℤ) : reps A s=k ↔ s∈topSums N d := by
    constructor
    · intro h
      have hpos : 0<reps B s := by
        by_contra! h'
        have H := hAzero s (by omega)
        omega
      have H := he s hpos
      exact (reps_intBox_top_iff N hN d s).mp (by rwa [←H])
    · intro h
      have H := reps_topSums N hN d h
      rw [he s (by change reps B s>0; change reps B s=k at H; omega)]
      exact H
  refine ⟨A,by omega,hbound,hiff,?_⟩
  intro S hSc hS
  have hsub : S⊆topSums N d := by
    by_contra h
    obtain ⟨s,hs,hst⟩ := not_subset.mp h
    have hnot : ¬topSums N d⊆S := by
      intro hh
      have H : topSums N d ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hh,by intro eq; exact hst (eq ▸ hs)⟩
      have H' := card_lt_card H
      rw [card_topSums N hN d] at H'
      omega
    obtain ⟨t,ht,htS⟩ := not_subset.mp hnot
    have hge := (hS s hs).2 t htS
    have htrep := (hiff t).mpr ht
    have hsrep : reps A s≠k := fun H=>(hst ((hiff s).mp H))
    have HB := hbound s
    omega
  have H (s : ℤ) (hs : s∈S) : 0<reps B s := by
    have H' := reps_topSums N hN d (hsub hs)
    change reps B s=k at H'
    omega
  have hfull : fullDiff A S=fullDiff B S := by
    unfold fullDiff
    apply biUnion_congr rfl
    intro s hs
    rw [fiberDiff_image A,fiberDiff_image B,hApos s (H s hs)]
  rw [hfull]
  exact card_fullDiff_top N hN d S hsub

#print axioms reps_intBox_top_iff
#print axioms popular_box_all_ties
end FreimanRestricted.Popular
