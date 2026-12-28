module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalRankBase
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

/-- Order (22): each pair block is consecutive in absolute rank, v_k is
inserted after j−1 blocks of the window e1, and v_r,v0 are the two maxima. -/
def fsSepCut (r j : ℕ) : ℕ := if j ≤ r then 2*(j-1) else r+j-2
def fsSepRaw (k r i : ℕ) : ℕ :=
  if i < r then 2*i-1 else if i < k then r+i-2 else 2*(i-k)
def fsInsert (c a : ℕ) : ℕ := if a ≤ c then a else a+1
def fsSepP (k r j i : ℕ) : ℕ :=
  if i=0 then k+r else if i=r then k+r-1 else if i=k then fsSepCut r j+1
  else fsInsert (fsSepCut r j) (fsSepRaw k r i)

theorem fsSepRaw_bounds (k r i : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (hi : i < k+r) (h0 : i ≠ 0) (hR : i ≠ r) (hK : i ≠ k) :
    1 ≤ fsSepRaw k r i ∧ fsSepRaw k r i ≤ k+r-3 := by
  unfold fsSepRaw
  split_ifs  <;> omega

theorem fsSepRaw_inj (k r i l : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (hi : i < k+r) (hl : l < k+r) (_h0 : i ≠ 0) (hR : i ≠ r) (hK : i ≠ k)
    (h0' : l ≠ 0) (hR' : l ≠ r) (hK' : l ≠ k)
    (he : fsSepRaw k r i=fsSepRaw k r l) : i=l := by
  unfold fsSepRaw at he
  split_ifs at he  <;> omega

theorem fsSepCut_bounds (k r j : ℕ) (hr : 2 ≤ r) (hrk : r < k) (hj : 1 ≤ j) (hjk : j < k) :
    fsSepCut r j ≤ k+r-3 := by
  unfold fsSepCut
  split_ifs  <;> omega

theorem fsSep_regular (k r j i : ℕ) (h0 : i  ≠  0) (hR : i  ≠  r) (hK : i  ≠  k) :
    fsSepP k r j i=fsInsert (fsSepCut r j) (fsSepRaw k r i) := by
  simp [fsSepP,h0,hR,hK]

theorem fsSep_order (k r j : ℕ) (hr : 2  ≤  r) (hrk : r  <  k) (hj : 1  ≤  j) (hjk : j  <  k) :
    RankOrder (k+r) (fsSepP k r j) := by
  have hc := fsSepCut_bounds k r j hr hrk hj hjk
  have hreg (i : ℕ) (hi : i  <  k+r) (h0 : i  ≠  0) (hR : i  ≠  r) (hK : i  ≠  k) :
      1  ≤  fsSepP k r j i ∧ fsSepP k r j i ≤ k+r-2 ∧ fsSepP k r j i ≠ fsSepCut r j+1 := by
    rw [fsSep_regular k r j i h0 hR hK]
    have H := fsSepRaw_bounds k r i hr hrk hi h0 hR hK
    unfold fsInsert
    split_ifs  <;> omega
  have h0v : fsSepP k r j 0=k+r := by simp [fsSepP]
  have hRv : fsSepP k r j r=k+r-1 := by simp [fsSepP,show r ≠ 0 by omega]
  have hKv : fsSepP k r j k=fsSepCut r j+1 := by simp [fsSepP,show k ≠ 0 by omega,show k ≠ r by omega]
  constructor
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val=0
    · rw [h0,h0v];omega
    by_cases hR : i.val=r
    · rw [hR,hRv];omega
    by_cases hK : i.val=k
    · rw [hK,hKv];omega
    have H := hreg i.val hi h0 hR hK
    omega
  · intro i l he
    have hi := i.isLt
    have hl := l.isLt
    apply Fin.ext
    change fsSepP k r j i.val=fsSepP k r j l.val at he
    have classify (a : ℕ) : a=0 ∨ a=r ∨ a=k ∨ (a ≠ 0 ∧ a ≠ r ∧ a ≠ k) := by omega
    rcases classify i.val with h0|hR|hK|⟨h0,hR,hK⟩  <;>
      rcases classify l.val with h0'|hR'|hK'|⟨h0',hR',hK'⟩
    all_goals try omega
    all_goals
      first
      | rw [h0,h0v] at he
        rw [hR',hRv] at he
        omega
      | rw [h0,h0v] at he
        rw [hK',hKv] at he
        omega
      | rw [hR,hRv] at he
        rw [h0',h0v] at he
        omega
      | rw [hR,hRv] at he
        rw [hK',hKv] at he
        omega
      | rw [hK,hKv] at he
        rw [h0',h0v] at he
        omega
      | rw [hK,hKv] at he
        rw [hR',hRv] at he
        omega
      | rw [h0,h0v] at he
        have H := hreg l.val hl h0' hR' hK'
        omega
      | rw [hR,hRv] at he
        have H := hreg l.val hl h0' hR' hK'
        omega
      | rw [hK,hKv] at he
        have H := hreg l.val hl h0' hR' hK'
        omega
      | rw [h0',h0v] at he
        have H := hreg i.val hi h0 hR hK
        omega
      | rw [hR',hRv] at he
        have H := hreg i.val hi h0 hR hK
        omega
      | rw [hK',hKv] at he
        have H := hreg i.val hi h0 hR hK
        omega
      | rw [fsSep_regular k r j i.val h0 hR hK,fsSep_regular k r j l.val h0' hR' hK'] at he
        apply fsSepRaw_inj k r i.val l.val hr hrk hi hl h0 hR hK h0' hR' hK'
        unfold fsInsert at he
        split_ifs at he  <;> omega

theorem fsSep_pair_consecutive (k r j i : ℕ) (_hr : 2  ≤  r) (hrk : r  <  k) (hj : 1  ≤  j) (_hjk : j  <  k)
    (hi : 1  ≤  i) (hir : i  <  r) :
    fsSepP k r j i+1=fsSepP k r j (k+i) := by
  rw [fsSep_regular k r j i (by omega) (by omega) (by omega),
    fsSep_regular k r j (k+i) (by omega) (by omega) (by omega)]
  have H1 : fsSepRaw k r i=2*i-1 := by simp [fsSepRaw,hir]
  have H2 : fsSepRaw k r (k+i)=2*i := by
    simp [fsSepRaw,show ¬k+i < r by omega,show ¬k+i < k by omega]
  rw [H1,H2]
  unfold fsInsert fsSepCut
  split_ifs  <;> omega

theorem fsSep_before (k r j x : ℕ) (hr : 2  ≤  r) (hrk : r  <  k) (hj : 1  ≤  j) (hjk : j  <  k)
    (hx : 1  ≤  x) (hxk : x ≤ k) :
    fsSepP k r j x < fsSepP k r j k ↔
      if j ≤ r then x < j else x ≤ j ∧ x ≠ r := by
  have hKv : fsSepP k r j k=fsSepCut r j+1 := by simp [fsSepP,show k ≠ 0 by omega,show k ≠ r by omega]
  rw [hKv]
  by_cases hR : x=r
  · rw [hR]
    have hRv : fsSepP k r j r=k+r-1 := by simp [fsSepP,show r ≠ 0 by omega]
    rw [hRv]
    have hc := fsSepCut_bounds k r j hr hrk hj hjk
    split_ifs  <;> omega
  by_cases hK : x=k
  · rw [hK,hKv]
    split_ifs  <;> omega
  rw [fsSep_regular k r j x (by omega) hR hK]
  unfold fsInsert fsSepRaw fsSepCut
  split_ifs  <;> omega

theorem fsSep_first_count (k r j : ℕ) (hr : 2  ≤  r) (hrk : r  <  k) (hj : 1  ≤  j) (hjk : j  <  k) :
    rankAt (k+r) k (fsSepP k r j) 1 (k-1)=j := by
  unfold rankAt
  have he : (1+(k-1))%(k+r)=k := by rw [show 1+(k-1)=k by omega,Nat.mod_eq_of_lt (by omega)]
  rw [he]
  by_cases h : j ≤ r
  · have H : (range k).filter (fun b=>fsSepP k r j ((1+b)%(k+r))  <  fsSepP k r j k)=range (j-1) := by
      ext b
      simp only [mem_filter,mem_range]
      by_cases hb : b  <  k
      · simp only [hb,true_and]
        rw [Nat.mod_eq_of_lt (by omega : 1+b  <  k+r),
          fsSep_before k r j (1+b) hr hrk hj hjk (by omega) (by omega),ite_eq_left h]
        omega
      · simp [hb,show ¬ b  <  j-1 by omega]
    rw [H,card_range]
    omega
  · have H : (range k).filter (fun b=>fsSepP k r j ((1+b)%(k+r))  <  fsSepP k r j k)=(range j).erase (r-1) := by
      ext b
      simp only [mem_filter,mem_range,mem_erase]
      by_cases hb : b  <  k
      · simp only [hb,true_and]
        rw [Nat.mod_eq_of_lt (by omega : 1+b  <  k+r),
          fsSep_before k r j (1+b) hr hrk hj hjk (by omega) (by omega),ite_eq_right h]
        omega
      · simp [hb,show ¬ b  <  j by omega]
    rw [H,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega

/-- A monotone auxiliary rank count skipping three exceptional indices. -/
def fsSkip (a b c i : ℕ) : ℕ :=
  i-(if a < i then 1 else 0)-(if b < i then 1 else 0)-(if c < i then 1 else 0)

theorem fsSkip_bounds (n a b c i : ℕ) (hA : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcn : c < n)
    (hi : 2 ≤ i) (hin : i < n) (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) :
    2 ≤ fsSkip a b c i ∧ fsSkip a b c i ≤ n-4 := by
  unfold fsSkip
  split_ifs  <;> omega

theorem fsSkip_inj (a b c i j : ℕ) (hA : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hi : 2 ≤ i) (hj : 2 ≤ j)
    (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) (ha' : j ≠ a) (hb' : j ≠ b) (hc' : j ≠ c)
    (h : fsSkip a b c i=fsSkip a b c j) : i=j := by
  unfold fsSkip at h
  split_ifs at h  <;> omega

/-- Order (24): ranks of v0,v1,v(k+1) are 1,2,3; ranks of v(k-r),vk are n−1,n. -/
def fsExteriorXP (k r i : ℕ) : ℕ :=
  if i=0 then 1 else if i=1 then 2 else if i=k+1 then 3
  else if i=k-r then k+r-1 else if i=k then k+r
  else fsSkip (k-r) k (k+1) i+2

/-- Order (25): ranks of v0,v1 are 1,2; ranks of v(k+1-r),vk,v(k+1) are n−2,n−1,n. -/
def fsExteriorAP (k r i : ℕ) : ℕ :=
  if i=0 then 1 else if i=1 then 2
  else if i=k+1-r then k+r-2 else if i=k then k+r-1 else if i=k+1 then k+r
  else fsSkip (k+1-r) k (k+1) i+1

theorem fsExteriorX_order (k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k-2) :
    RankOrder (k+r) (fsExteriorXP k r) := by
  constructor
  · intro i
    have hi := i.isLt
    unfold fsExteriorXP
    split_ifs with h0 h1 hK1 hA hK
    all_goals try omega
    have H := fsSkip_bounds (k+r) (k-r) k (k+1) i.val (by omega) (by omega) (by omega) (by omega)
      (by omega) hi hA hK hK1
    omega
  · intro i j he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    change fsExteriorXP k r i.val=fsExteriorXP k r j.val at he
    unfold fsExteriorXP at he
    split_ifs at he with h0 h1 hK1 hA hK h0' h1' hK1' hA' hK'
    all_goals try omega
    all_goals
      first
      | apply fsSkip_inj (k-r) k (k+1) i.val j.val (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      | have H := fsSkip_bounds (k+r) (k-r) k (k+1) i.val (by omega) (by omega) (by omega) (by omega)
          (by omega) hi (by omega) (by omega) (by omega)
        omega
      | have H := fsSkip_bounds (k+r) (k-r) k (k+1) j.val (by omega) (by omega) (by omega) (by omega)
          (by omega) hj (by omega) (by omega) (by omega)
        omega

theorem fsExteriorA_order (k r : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k-2) :
    RankOrder (k+r) (fsExteriorAP k r) := by
  constructor
  · intro i
    have hi := i.isLt
    unfold fsExteriorAP
    split_ifs with h0 h1 hA hK hK1
    all_goals try omega
    have H := fsSkip_bounds (k+r) (k+1-r) k (k+1) i.val (by omega) (by omega) (by omega) (by omega)
      (by omega) hi hA hK hK1
    omega
  · intro i j he
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    change fsExteriorAP k r i.val=fsExteriorAP k r j.val at he
    unfold fsExteriorAP at he
    split_ifs at he
    all_goals try omega
    all_goals
      first
      | apply fsSkip_inj (k+1-r) k (k+1) i.val j.val (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      | have H := fsSkip_bounds (k+r) (k+1-r) k (k+1) i.val (by omega) (by omega) (by omega) (by omega)
          (by omega) hi (by omega) (by omega) (by omega)
        omega
      | have H := fsSkip_bounds (k+r) (k+1-r) k (k+1) j.val (by omega) (by omega) (by omega) (by omega)
          (by omega) hj (by omega) (by omega) (by omega)
        omega

end LSZTightCycles.GeneralCycle
