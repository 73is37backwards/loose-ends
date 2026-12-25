module

public import problems.freiman_restricted_deficit.lean.PopularPadding
public import problems.freiman_restricted_deficit.lean.CeilLog

@[expose] public section


namespace FreimanRestricted.Popular
open Finset
open scoped BigOperators

/-- For q=2N-1, all selected fibers have maximal representation and
exactly m(q-1)^d different differences, even after padding to n integers. -/
theorem popular_box (N : ℤ) (hN:3≤N) (d m n : ℕ) (hd:0<d)
    (hmd:m≤2^d) (hn:((2*N-1).toNat)^d≤n) :
    ∃ A S : Finset ℤ, A.card=n ∧ S.card=m ∧ IsPopular A S ∧
      (fullDiff A S).card=m*((2*N-2).toNat)^d := by
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq
    (by simpa [card_topSums N hN d] using hmd : m≤(topSums N d).card)
  have hpop := subset_top_popular N hN d S hS
  have hc : ∀ s∈S, 2≤reps (intBox N d) s := by
    intro s hs
    rw [reps_topSums N hN d (hS hs)]
    calc
      2≤(2*N-2).toNat := by omega
      _ = ((2*N-2).toNat)^1 := by simp
      _ ≤ ((2*N-2).toNat)^d := Nat.pow_le_pow_right (by omega) hd
  obtain ⟨A,_,hAc,hpA,hDA⟩ := pad_popular _ _ hpop hc n (by simpa [card_intBox N hN d] using hn)
  refine ⟨A,S,hAc,hSc,hpA,?_⟩
  rw [hDA,card_fullDiff_top N hN d S hS,hSc]

lemma popular_upper (A S : Finset ℤ) (hS : IsPopular A S) (hn:0<A.card)
    (hm:2≤S.card) :
    let d:=Nat.clog 2 S.card
    (A.card:ℝ)^(1-1/(d:ℝ))/(32*(S.card:ℝ)^2) <
      (A.card:ℝ)*(S.card:ℝ)-(fullDiff A S).card := by
  have H := freiman_upper_clog A (fullGraph A S) (fullGraph_subset A S) hn
  rw [sum_fullGraph A S (fun s hs=>(hS s hs).1),diff_fullGraph] at H
  exact H hm

/-- Explicit lower example for every n≥5^d, with the most represented
sum-fiber condition. The odd side length is within two of n^(1/d). -/
theorem popular_lower (n m d : ℕ) (hd : 0<d) (hmd : m≤2^d) (hn : 5^d≤n) :
    ∃ A S : Finset ℤ, A.card=n ∧ S.card=m ∧ IsPopular A S ∧
      (m:ℝ)*(n:ℝ)-(fullDiff A S).card≤(3:ℝ)*(m:ℝ)*(d:ℝ)*(n:ℝ)^(1-1/(d:ℝ)) := by
  have hdpos : (0:ℝ)<d := by exact_mod_cast hd
  have hnpos : (0:ℝ)<n := by
    have H : 0<(5:ℕ)^d := by positivity
    exact_mod_cast H.trans_le hn
  let r : ℝ := (n:ℝ)^(1/(d:ℝ))
  have hrpos : 0<r := Real.rpow_pos_of_pos hnpos _
  have hrpow : r^d=(n:ℝ) := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul hnpos.le]
    rw [show 1/(d:ℝ)*(d:ℝ)=1 by field_simp [hdpos.ne'],Real.rpow_one]
  have hr5 : 5≤r := by
    by_contra! h
    have hp : r^d<(5:ℝ)^d := pow_lt_pow_left₀ h hrpos.le hd.ne'
    rw [hrpow] at hp
    have hn' : (5:ℝ)^d ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  let k : ℕ := ⌊r⌋₊
  have hkr : (k:ℝ)≤r := Nat.floor_le hrpos.le
  have hrk : r<(k:ℝ)+1 := Nat.lt_floor_add_one r
  have hk : 5≤k := Nat.le_floor hr5
  let N : ℤ := (((k+1)/2:ℕ):ℤ)
  have hN : 3≤N := by dsimp [N]; omega
  let q := (2*N-1).toNat
  have hq : 5≤q := by dsimp [q]; omega
  have hqk : q≤k ∧ k≤q+1 := by dsimp [q,N]; omega
  have hqr : (q:ℝ)≤r := (by exact_mod_cast hqk.1 : (q:ℝ)≤k).trans hkr
  have hrq : r<(q:ℝ)+2 := by
    have H : (k:ℝ)≤(q:ℝ)+1 := by exact_mod_cast hqk.2
    linarith
  have hqn : q^d≤n := by
    have H := pow_le_pow_left₀ (by positivity : 0≤(q:ℝ)) hqr d
    rw [hrpow] at H
    exact_mod_cast H
  obtain ⟨A,S,hA,hS,hpop,hD⟩ := popular_box N hN d m n hd hmd hqn
  have hq' : (2*N-2).toNat=q-1 := by dsimp [q]; omega
  rw [hq'] at hD
  refine ⟨A,S,hA,hS,hpop,?_⟩
  have hD' : ((fullDiff A S).card:ℝ)=(m:ℝ)*((q:ℝ)-1)^d := by
    rw [hD,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have hqp : (q:ℝ)^d ≤ r^d := pow_le_pow_left₀ (by positivity) hqr d
  have hgap := abs_pow_sub_pow_le (a:=r) (b:=(q:ℝ)) (n:=d)
  rw [abs_of_nonneg (sub_nonneg.mpr hqp),abs_of_nonneg (sub_nonneg.mpr hqr),
    abs_of_nonneg hrpos.le,abs_of_nonneg (by positivity : 0≤(q:ℝ)),max_eq_left hqr,hrpow] at hgap
  have hg1 : (n:ℝ)-(q:ℝ)^d≤2*(d:ℝ)*r^(d-1) := by
    calc
      _ ≤ (d:ℝ)*(r-(q:ℝ))*r^(d-1) := by simpa [mul_assoc,mul_left_comm,mul_comm] using hgap
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (show r-(q:ℝ)≤2 by linarith) hdpos.le
        have J := mul_le_mul_of_nonneg_right H (by positivity : 0≤r^(d-1))
        simpa [mul_assoc,mul_left_comm,mul_comm] using J
  have hqreal : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqp2 : ((q:ℝ)-1)^d≤(q:ℝ)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
  have hgap2 := abs_pow_sub_pow_le (a:=(q:ℝ)) (b:=((q:ℝ)-1)) (n:=d)
  rw [abs_of_nonneg (sub_nonneg.mpr hqp2),show (q:ℝ)-((q:ℝ)-1)=1 by ring,abs_one,one_mul,
    abs_of_nonneg (by positivity : 0≤(q:ℝ)),abs_of_nonneg (by linarith : 0≤(q:ℝ)-1),
    max_eq_left (by linarith)] at hgap2
  have hg2 : (q:ℝ)^d-((q:ℝ)-1)^d≤(d:ℝ)*r^(d-1) :=
    hgap2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqr _) hdpos.le)
  have hre : r^(d-1)=(n:ℝ)^(1-1/(d:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul hnpos.le,Nat.cast_sub hd,Nat.cast_one]
    congr 1
    field_simp [hdpos.ne']
  rw [hD',←hre]
  have H : (n:ℝ)-((q:ℝ)-1)^d≤3*(d:ℝ)*r^(d-1) := by linarith only [hg1,hg2]
  have H' := mul_le_mul_of_nonneg_left H (by positivity : 0≤(m:ℝ))
  linarith only [H']

def feasiblePopular (n m : ℕ) : Set ℕ :=
  {k | ∃ A S : Finset ℤ, A.card=n ∧ S.card=m ∧ IsPopular A S ∧ (fullDiff A S).card=k}

/-- The actual Freiman–Stanchescu most-popular-fiber extremum has the same
sharp deficit exponent. This is stronger than an unrestricted pair lower bound. -/
theorem freiman_stanchescu_popular_optimum (n m : ℕ) (hm:2≤m)
    (hn:5^(Nat.clog 2 m)≤n) :
    let d := Nat.clog 2 m
    ∃ K : ℕ, IsGreatest (feasiblePopular n m) K ∧
      (n:ℝ)^(1-1/(d:ℝ))/(32*(m:ℝ)^2)<(n:ℝ)*(m:ℝ)-(K:ℝ) ∧
      (n:ℝ)*(m:ℝ)-(K:ℝ)≤3*(m:ℝ)*(d:ℝ)*(n:ℝ)^(1-1/(d:ℝ)) := by
  classical
  dsimp only
  obtain ⟨hd,_,hmd⟩:=binary_dimension m hm
  obtain ⟨A,S,hA,hS,hpop,hbound⟩:=popular_lower n m (Nat.clog 2 m) hd hmd hn
  let F:= (range (n*m+1)).filter (fun k => k∈feasiblePopular n m)
  have hf (k : ℕ) : k∈F ↔ k∈feasiblePopular n m := by
    constructor
    · intro h; exact (mem_filter.mp h).2
    · intro h
      obtain ⟨B,T,hB,hT,hp,hk⟩:=h
      have H:=fullDiff_card_le B T
      rw [hB,hT,hk] at H
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨B,T,hB,hT,hp,hk⟩⟩
  have hw : (fullDiff A S).card∈feasiblePopular n m := ⟨A,S,hA,hS,hpop,rfl⟩
  have hF : F.Nonempty := ⟨_,(hf _).2 hw⟩
  let K := F.max' hF
  have hK : IsGreatest (feasiblePopular n m) K := ⟨(hf K).1 (max'_mem F hF),
    fun k hk=>le_max' F _ ((hf _).2 hk)⟩
  refine ⟨K,hK,?_,?_⟩
  · obtain ⟨B,T,hB,hT,hp,hK'⟩:=hK.1
    have hn' : 0<n := (Nat.pow_pos (by decide : 0<5)).trans_le hn
    have H := popular_upper B T hp (by rwa [hB]) (by rwa [hT])
    simpa [hB,hT,hK'] using H
  · have H := hK.2 hw
    have H' : ((fullDiff A S).card:ℝ)≤(K:ℝ) := by exact_mod_cast H
    exact (sub_le_sub_left H' _).trans (by simpa [mul_comm] using hbound)

#print axioms popular_box
#print axioms popular_lower
#print axioms freiman_stanchescu_popular_optimum
end FreimanRestricted.Popular
