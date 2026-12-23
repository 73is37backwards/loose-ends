module

public import problems.freiman_local_ap_free.lean.Graph
public import problems.freiman_local_ap_free.lean.Compression

@[expose] public section
open scoped BigOperators Classical
open Finset
namespace FreimanLocal
noncomputable section

abbrev GapWord (t:ℕ) := Fin (t+1)→Fin (gapCap (t+3))

def wordDigit {t:ℕ} (v:GapWord t) (r:Fin (t+1)) : ℕ := (v r).val+1

def wordGap {t:ℕ} (v w:GapWord t) (r:ℕ) : ℕ :=
  if h:r<t+1 then wordDigit v ⟨r,h⟩ else wordDigit w ⟨t,by omega⟩

def WordEdge {t:ℕ} (v w:GapWord t) : Prop :=
  (∀ r:ℕ,∀ hr:r<t, v ⟨r+1,by omega⟩=w ⟨r,by omega⟩) ∧
  ∀ i j k:ℕ,i<j→j<k→k≤t+2→
    (∑ r∈Ico i j,wordGap v w r)≠(∑ r∈Ico j k,wordGap v w r)

def wordWeight {t:ℕ} (_v w:GapWord t) : ℕ := wordDigit w ⟨t,by omega⟩

def toWalk {t:ℕ} (g:ℕ→ℕ) (hg:∀i,0<g i) (hcap:∀i,g i≤gapCap (t+3)) (n:ℕ) : GapWord t :=
  fun r=>⟨g (n+r.val)-1,by have:=hg (n+r.val);have:=hcap (n+r.val);omega⟩

theorem toWalk_digit {t:ℕ} (g:ℕ→ℕ) (hg:∀i,0<g i) (hcap:∀i,g i≤gapCap (t+3)) (n:ℕ) (r:Fin (t+1)) :
    wordDigit (toWalk g hg hcap n) r=g (n+r.val) := by
  unfold wordDigit toWalk
  dsimp
  have:=hg (n+r.val)
  omega

theorem toWalk_gap {t:ℕ} (g:ℕ→ℕ) (hg:∀i,0<g i) (hcap:∀i,g i≤gapCap (t+3)) (n r:ℕ)
    (hr:r<t+2) :
    wordGap (toWalk g hg hcap n) (toWalk g hg hcap (n+1)) r=g (n+r) := by
  unfold wordGap
  split
  · rw [toWalk_digit]
  · rw [toWalk_digit]
    congr 1
    dsimp
    omega

theorem sum_Ico_shift (g:ℕ→ℕ) (n i j:ℕ) :
    (∑ r∈Ico i j,g (n+r))=∑ r∈Ico (n+i) (n+j),g r := by
  simpa [Nat.add_comm] using (Finset.sum_Ico_add' g i j (c:=n))

theorem toWalk_valid {t:ℕ} (g:ℕ→ℕ) (hg:GapValid (t+3) g) (hcap:∀i,g i≤gapCap (t+3)) :
    Walk WordEdge (toWalk g hg.1 hcap) := by
  intro n
  constructor
  · intro r hr
    apply Fin.ext
    unfold toWalk
    dsimp
    congr 2
    omega
  · intro i j k hij hjk hk h
    have H := hg.2 (n+i) (n+j) (n+k) (by omega) (by omega) (by omega)
    apply H
    rw [←sum_Ico_shift g n i j,←sum_Ico_shift g n j k]
    have h1 : (∑ r∈Ico i j,wordGap (toWalk g hg.1 hcap n) (toWalk g hg.1 hcap (n+1)) r) =
        ∑ r∈Ico i j,g (n+r) := by
      apply sum_congr rfl
      intro r hr
      exact toWalk_gap g hg.1 hcap n r (by have:=mem_Ico.mp hr;omega)
    have h2 : (∑ r∈Ico j k,wordGap (toWalk g hg.1 hcap n) (toWalk g hg.1 hcap (n+1)) r) =
        ∑ r∈Ico j k,g (n+r) := by
      apply sum_congr rfl
      intro r hr
      exact toWalk_gap g hg.1 hcap n r (by have:=mem_Ico.mp hr;omega)
    rwa [h1,h2] at h

def fromWalk {t:ℕ} (p:ℕ→GapWord t) (i:ℕ) : ℕ := wordDigit (p i) ⟨0,by omega⟩

theorem fromWalk_digit {t:ℕ} (p:ℕ→GapWord t) (hp:Walk WordEdge p) (n r:ℕ) (hr:r<t+1) :
    wordDigit (p n) ⟨r,hr⟩=fromWalk p (n+r) := by
  induction r generalizing n with
  | zero => simp [fromWalk]
  | succ r ih =>
    have H := (hp n).1 r (by omega)
    unfold wordDigit
    rw [H]
    have H' := ih (n+1) (by omega)
    unfold wordDigit at H'
    simpa [Nat.add_right_comm n 1 r,Nat.add_assoc] using H'

theorem fromWalk_gap {t:ℕ} (p:ℕ→GapWord t) (hp:Walk WordEdge p) (n r:ℕ)
    (hr:r<t+2) :
    wordGap (p n) (p (n+1)) r=fromWalk p (n+r) := by
  unfold wordGap
  split
  · exact fromWalk_digit p hp n r (by omega)
  · rw [fromWalk_digit p hp (n+1) t (by omega)]
    congr 1
    omega

theorem fromWalk_valid {t:ℕ} (p:ℕ→GapWord t) (hp:Walk WordEdge p) :
    GapValid (t+3) (fromWalk p) := by
  constructor
  · intro i;unfold fromWalk wordDigit;omega
  · intro i j k hij hjk hk h
    have H := (hp i).2 0 (j-i) (k-i) (by omega) (by omega) (by omega)
    apply H
    have h1 : (∑ r∈Ico 0 (j-i),wordGap (p i) (p (i+1)) r) =
        ∑ r∈Ico 0 (j-i),fromWalk p (i+r) := by
      apply sum_congr rfl
      intro r hr
      exact fromWalk_gap p hp i r (by have:=mem_Ico.mp hr;omega)
    have h2 : (∑ r∈Ico (j-i) (k-i),wordGap (p i) (p (i+1)) r) =
        ∑ r∈Ico (j-i) (k-i),fromWalk p (i+r) := by
      apply sum_congr rfl
      intro r hr
      exact fromWalk_gap p hp i r (by have:=mem_Ico.mp hr;omega)
    rw [h1,h2,sum_Ico_shift,sum_Ico_shift]
    simpa only [Nat.add_zero,Nat.add_sub_of_le (by omega : i≤j),Nat.add_sub_of_le (by omega : i≤k)] using h

theorem walk_cost {t:ℕ} (p:ℕ→GapWord t) (hp:Walk WordEdge p) (n:ℕ) :
    cost wordWeight p n=∑ r∈range n,(fromWalk p (r+(t+1)):ℚ) := by
  unfold cost
  apply sum_congr rfl
  intro r _
  unfold wordWeight
  rw [fromWalk_digit p hp (r+1) t (by omega)]
  congr 2
  omega

theorem power_gap_valid (s:ℕ) : GapValid s (fun i=>2^i) := by
  constructor
  · intro; positivity
  · intro i j k hij hjk hs he
    change (∑ r∈Ico i j,(2:ℕ)^r)=(∑ r∈Ico j k,(2:ℕ)^r) at he
    have Hsum : ∀ m:ℕ, ∑ r∈range m,(2:ℕ)^r=2^m-1 := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ,ih,pow_succ]
        have : 0<(2:ℕ)^j := by positivity
        omega
    have h1 : (∑ r∈Ico i j,(2:ℕ)^r)≤2^j-1 := by
      rw [←Hsum j]
      apply sum_le_sum_of_subset_of_nonneg
      · intro r hr
        exact mem_range.mpr (mem_Ico.mp hr).2
      · intro _ _ _; exact Nat.zero_le _
    have h2 : (2:ℕ)^j≤∑ r∈Ico j k,(2:ℕ)^r :=
      single_le_sum (fun _ _=>Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,hjk⟩)
    have : 0<(2:ℕ)^j := by positivity
    omega

theorem periodic_sum_shift (g:ℕ→ℕ) {L:ℕ} (_hL:0<L) (hper:∀ i,g (i+L)=g i) (a:ℕ) :
    (∑ r∈range L,g (r+a))=∑ r∈range L,g r := by
  induction a with
  | zero => simp
  | succ a ih =>
    have H : (∑ r∈range L,g (r+a+1))+g a=(∑ r∈range L,g (r+a))+g (a+L) := by
      have h := sum_range_succ (fun r=>g (r+a)) L
      have h' := sum_range_succ' (fun r=>g (r+a)) L
      rw [h] at h'
      simpa [Nat.add_comm L a,Nat.add_right_comm] using h'.symm
    rw [hper] at H
    simpa [Nat.add_assoc] using (Nat.add_right_cancel (H.trans (congrArg (fun x=>x+g a) ih)))

theorem gap_optimal_mean (t:ℕ) :
    ∃ μ:ℚ,0<μ ∧ ∃ L:ℕ,0<L ∧ L≤Fintype.card (GapWord t) ∧ ∃ g:ℕ→ℕ,
      GapValid (t+3) g ∧ (∀ i,g (i+L)=g i) ∧
      (∑ r∈range L,(g r:ℚ))=μ*(L:ℚ) ∧
      ∀ q:ℕ→ℕ,GapValid (t+3) q→∀ n:ℕ,
        μ*((n:ℚ)-(t+1:ℕ)-Fintype.card (GapWord t))≤∑ r∈range n,(q r:ℚ) := by
  have H := power_gap_valid (t+3)
  have hc := bounded_cap H
  have hb := bounded_valid H
  obtain ⟨μ,hμ,L,hL,hLN,p,hp,hper,hmean,hopt⟩ :=
    finite_mean_cycle (@WordEdge t) (@wordWeight t) (fun _ _ _=>by unfold wordWeight wordDigit;omega)
      ⟨toWalk _ hb.1 hc,toWalk_valid _ hb hc⟩
  let g:=fromWalk p
  have hgper : ∀ i,g (i+L)=g i := by intro i;simp [g,fromWalk,hper]
  refine ⟨μ,hμ,L,hL,hLN,g,fromWalk_valid p hp,hgper,?_,?_⟩
  · rw [walk_cost p hp] at hmean
    have Hshift := periodic_sum_shift g hL hgper (t+1)
    exact_mod_cast (show (∑ r∈range L,(g r:ℚ))=μ*(L:ℚ) from by
      rw [←hmean]
      exact_mod_cast Hshift.symm)
  · intro q hq n
    let b:=boundedGaps (t+3) q
    let v:=toWalk b (bounded_valid hq).1 (bounded_cap hq)
    have hv : Walk WordEdge v := toWalk_valid _ (bounded_valid hq) (bounded_cap hq)
    by_cases hn : n<t+1
    · apply (mul_nonpos_of_nonneg_of_nonpos hμ.le _).trans (sum_nonneg (fun _ _=>by positivity))
      have Hn : (n:ℚ)≤(t+1:ℕ) := by exact_mod_cast Nat.le_of_lt hn
      linarith [show (0:ℚ)≤Fintype.card (GapWord t) by positivity]
    · have H := hopt v hv (n-(t+1))
      have hcost : cost wordWeight v (n-(t+1))=∑ r∈range (n-(t+1)),(b (t+1+r):ℚ) := by
        unfold cost wordWeight
        apply sum_congr rfl
        intro r _
        dsimp [v]
        rw [toWalk_digit]
        congr 2
        dsimp
        omega
      rw [hcost] at H
      have hh : (∑ r∈range (n-(t+1)),(b (t+1+r):ℚ))≤∑ r∈range n,(q r:ℚ) := by
        calc
          _ ≤ ∑ r∈range (n-(t+1)),(q (t+1+r):ℚ) := by
            apply sum_le_sum
            intro r _
            exact_mod_cast bounded_le (t+3) q (t+1+r)
          _ ≤ _ := by
            conv_rhs => rw [show n=t+1+(n-(t+1)) by omega,sum_range_add]
            exact le_add_of_nonneg_left (sum_nonneg (fun _ _=>by positivity))
      have hn' : t+1≤n := by omega
      rw [Nat.cast_sub hn'] at H
      exact H.trans hh

#print axioms gap_optimal_mean

end
end FreimanLocal

