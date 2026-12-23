module

public import problems.freiman_local_ap_free.lean.GraphBridge

@[expose] public section
open scoped BigOperators Classical
open Finset
namespace FreimanLocal
noncomputable section

def LocalAPFree (s:ℕ) (a:ℕ→ℕ) : Prop :=
  StrictMono a ∧ ∀ i j k, i<j→j<k→k-i<s→a i+a k≠2*a j

def positions (g:ℕ→ℕ) (a0:ℕ) (n:ℕ) : ℕ := a0+∑ r∈range n,g r

def gapOf (a:ℕ→ℕ) (n:ℕ) : ℕ := a (n+1)-a n

theorem positions_step (g:ℕ→ℕ) (a0 n:ℕ) :
    positions g a0 (n+1)=positions g a0 n+g n := by simp [positions,sum_range_succ,Nat.add_assoc]

theorem positions_mono (g:ℕ→ℕ) (hg:∀i,0<g i) (a0:ℕ) :
    StrictMono (positions g a0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [positions_step]
  have:=hg n
  omega

theorem positions_sum_Ico (g:ℕ→ℕ) (a0:ℕ) {i j:ℕ} (h:i≤j) :
    positions g a0 j=positions g a0 i+∑r∈Ico i j,g r := by
  unfold positions
  rw [←sum_range_add_sum_Ico g h]
  omega

theorem positions_valid {s:ℕ} {g:ℕ→ℕ} (hg:GapValid s g) (a0:ℕ) :
    LocalAPFree s (positions g a0) := by
  constructor
  · exact positions_mono g hg.1 a0
  · intro i j k hij hjk hs he
    have H1 := positions_sum_Ico g a0 hij.le
    have H2 := positions_sum_Ico g a0 hjk.le
    exact hg.2 i j k hij hjk hs (by omega)

theorem gapOf_positions {a:ℕ→ℕ} (ha:StrictMono a) (n:ℕ) :
    positions (gapOf a) (a 0) n=a n := by
  induction n with
  | zero=>simp [positions]
  | succ n ih=>
    rw [positions_step,ih]
    unfold gapOf
    have hstep : a n<a (n+1) := ha (Nat.lt_succ_self n)
    omega

theorem gapOf_valid {s:ℕ} {a:ℕ→ℕ} (ha:LocalAPFree s a) : GapValid s (gapOf a) := by
  constructor
  · intro n
    unfold gapOf
    have hstep : a n<a (n+1) := ha.1 (Nat.lt_succ_self n)
    omega
  · intro i j k hij hjk hs he
    have H1:=positions_sum_Ico (gapOf a) (a 0) hij.le
    have H2:=positions_sum_Ico (gapOf a) (a 0) hjk.le
    simp_rw [gapOf_positions ha.1] at H1 H2
    exact ha.2 i j k hij hjk hs (by omega)

theorem seq_ge_index {a:ℕ→ℕ} (ha:StrictMono a) (n:ℕ) : n≤a n := by
  induction n with
  | zero=>omega
  | succ n ih=>have hstep : a n<a (n+1) := ha (Nat.lt_succ_self n);omega

def countSequence (a:ℕ→ℕ) (X:ℕ) : ℕ :=
  ((range (X+1)).filter (fun i=>a i≤X)).card

theorem cutoff_count {a:ℕ→ℕ} (ha:StrictMono a) (X:ℕ) :
    a (countSequence a X)>X ∧ ∀ i < countSequence a X,a i≤X := by
  have hex : ∃ n,X<a n := ⟨X+1,by have:=seq_ge_index ha (X+1);omega⟩
  let m:=Nat.find hex
  have hm : X<a m := Nat.find_spec hex
  have hsmall : ∀ i < m,a i≤X := by
    intro i hi
    exact le_of_not_gt (fun h=>by have:=Nat.find_min' hex h;omega)
  have he : (range (X+1)).filter (fun i=>a i≤X)=range m := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · intro hi
      by_contra! h
      have:=ha.monotone h
      omega
    · intro hi
      have h:=hsmall i hi
      have:=seq_ge_index ha i
      exact ⟨by omega,h⟩
  unfold countSequence
  rw [he,card_range]
  exact ⟨hm,hsmall⟩

theorem periodic_positions {g:ℕ→ℕ} {L:ℕ} (hL:0<L) (hper:∀ i,g (i+L)=g i) (n:ℕ) :
    positions g 0 (n+L)=positions g 0 n+positions g 0 L := by
  unfold positions
  simp only [zero_add]
  rw [sum_range_add]
  congr 1
  simpa [Nat.add_comm] using periodic_sum_shift g hL hper n

theorem periodic_positions_upper {g:ℕ→ℕ} (hg:∀i,0<g i) {L:ℕ} (hL:0<L)
    (hper:∀i,g (i+L)=g i) {μ:ℚ} (hμ:0<μ)
    (hmean:(∑r∈range L,(g r:ℚ))=μ*(L:ℚ)) (n:ℕ) :
    (positions g 0 n:ℚ)≤μ*((n:ℚ)+L) := by
  have hW : (positions g 0 L:ℚ)=μ*(L:ℚ) := by simp [positions,hmean]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn:n<L
    · have hmon := (positions_mono g hg 0).monotone hn.le
      have hmon' : (positions g 0 n:ℚ)≤positions g 0 L := by exact_mod_cast hmon
      rw [hW] at hmon'
      linarith [mul_nonneg hμ.le (show (0:ℚ)≤n by positivity)]
    · have hlt:n-L<n := by omega
      have H:=ih (n-L) hlt
      have he := periodic_positions hL hper (n-L)
      rw [Nat.sub_add_cancel (by omega : L≤n)] at he
      have he' : (positions g 0 n:ℚ)=(positions g 0 (n-L):ℚ)+(positions g 0 L:ℚ) := by exact_mod_cast he
      rw [Nat.cast_sub (by omega : L≤n)] at H
      rw [he',hW]
      linarith

theorem freiman_local_density (t:ℕ) :
    ∃ μ:ℚ,0<μ ∧ ∃ L:ℕ,0<L ∧ L≤Fintype.card (GapWord t) ∧ ∃ a:ℕ→ℕ,
      LocalAPFree (t+3) a ∧ (∀ n,a (n+L)=a n+a L) ∧
      (a L:ℚ)=μ*(L:ℚ) ∧
      (∀ X:ℕ,(X:ℚ)-μ*(countSequence a X:ℚ)≤μ*(L:ℚ)) ∧
      (∀ b:ℕ→ℕ,LocalAPFree (t+3) b→∀ X:ℕ,
        μ*(countSequence b X:ℚ)-(X:ℚ)≤μ*((t+2:ℕ)+Fintype.card (GapWord t))) := by
  obtain ⟨μ,hμ,L,hL,hLN,g,hg,hper,hmean,hopt⟩:=gap_optimal_mean t
  let a:=positions g 0
  have ha := positions_valid hg 0
  refine ⟨μ,hμ,L,hL,hLN,a,ha,periodic_positions hL hper,by simp [a,positions,hmean],?_,?_⟩
  · intro X
    have hcut := (cutoff_count ha.1 X).1
    have hcut' : (X:ℚ)<a (countSequence a X) := by exact_mod_cast hcut
    have H := periodic_positions_upper hg.1 hL hper hμ hmean (countSequence a X)
    dsimp [a] at hcut'
    linarith
  · intro b hb X
    let m:=countSequence b X
    by_cases hm:m=0
    · change μ*(m:ℚ)-(X:ℚ)≤_
      rw [hm,Nat.cast_zero,mul_zero]
      have h0 : (0:ℚ)≤μ*((t+2:ℕ)+Fintype.card (GapWord t)) := by positivity
      linarith [show (0:ℚ)≤X by positivity]
    · have hcut := (cutoff_count hb.1 X).2 (m-1) (by omega)
      have H := hopt (gapOf b) (gapOf_valid hb) (m-1)
      have hb' : (∑r∈range (m-1),(gapOf b r:ℚ))≤(b (m-1):ℚ) := by
        have h:=gapOf_positions hb.1 (m-1)
        unfold positions at h
        have hh : (∑r∈range (m-1),gapOf b r)≤b (m-1) := by omega
        exact_mod_cast hh
      have hcut' : (b (m-1):ℚ)≤X := by exact_mod_cast hcut
      have H' := H.trans (hb'.trans hcut')
      rw [Nat.cast_sub (by omega : 1 ≤ m)] at H'
      change μ*(m:ℚ)-(X:ℚ)≤_
      push_cast at H' ⊢
      linarith

#print axioms freiman_local_density
end
end FreimanLocal

