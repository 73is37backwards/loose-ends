module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeOrder
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle

/-- The finite integer parameters of the large-gcd order (Section 6). -/
structure FSLargePlan where
  t : ℕ
  L : ℕ
  g1 : ℕ
  g2 : ℕ
  g3 : ℕ
  cut1 : ℕ
  cut2 : ℕ
  reversed : Bool
  deriving DecidableEq

def FSLargePlan.gsum (P : FSLargePlan) := P.g1+P.g2+P.g3

def FSLargePlan.stride (P : FSLargePlan) := 2*P.L+1

def FSLargePlan.d (P : FSLargePlan) := P.gsum+(2*P.t+2)*P.stride

def FSLargePlan.activeIndex (P : FSLargePlan) (c : ℕ) := (c-P.gsum)/P.stride

def FSLargePlan.offset (P : FSLargePlan) (c : ℕ) := (c-P.gsum)%P.stride

def FSLargePlan.activeClass (P : FSLargePlan) (a : ℕ) := P.gsum+a*P.stride+P.L

def FSLargePlan.auxClass (P : FSLargePlan) (a s : ℕ) := P.gsum+a*P.stride+s

theorem fsLarge_stride_pos (P : FSLargePlan) : 0<P.stride := by unfold FSLargePlan.stride; omega

theorem fsLarge_active_bound (P : FSLargePlan) {a : ℕ} (ha : a<2*P.t+2) : P.activeClass a<P.d := by
  have h := Nat.mul_le_mul_right P.stride (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h
  unfold FSLargePlan.activeClass FSLargePlan.d
  have H : P.L<P.stride := by unfold FSLargePlan.stride; omega
  omega

theorem fsLarge_aux_bound (P : FSLargePlan) {a s : ℕ} (ha : a<2*P.t+2) (hs : s<P.stride) :
    P.auxClass a s<P.d := by
  have h := Nat.mul_le_mul_right P.stride (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h
  unfold FSLargePlan.auxClass FSLargePlan.d
  omega

theorem fsLarge_aux_index (P : FSLargePlan) {a s : ℕ} (hs : s<P.stride) :
    P.activeIndex (P.auxClass a s)=a := by
  unfold FSLargePlan.activeIndex FSLargePlan.auxClass
  rw [show P.gsum+a*P.stride+s-P.gsum=a*P.stride+s by omega,mul_comm a,Nat.mul_add_div (fsLarge_stride_pos P),Nat.div_eq_of_lt hs,Nat.add_zero]

theorem fsLarge_aux_offset (P : FSLargePlan) {a s : ℕ} (hs : s<P.stride) :
    P.offset (P.auxClass a s)=s := by
  unfold FSLargePlan.offset FSLargePlan.auxClass
  rw [show P.gsum+a*P.stride+s-P.gsum=a*P.stride+s by omega,mul_comm a,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]

theorem fsLarge_active_index (P : FSLargePlan) (a : ℕ) : P.activeIndex (P.activeClass a)=a :=
  fsLarge_aux_index P (by unfold FSLargePlan.stride; omega : P.L<P.stride)

theorem fsLarge_active_offset (P : FSLargePlan) (a : ℕ) : P.offset (P.activeClass a)=P.L :=
  fsLarge_aux_offset P (by unfold FSLargePlan.stride; omega : P.L<P.stride)

theorem fsLarge_class_decomp (P : FSLargePlan) {c : ℕ} (hlo : P.gsum≤c) (hhi : c<P.d) :
    P.activeIndex c<2*P.t+2 ∧ P.offset c<P.stride ∧
      P.auxClass (P.activeIndex c) (P.offset c)=c := by
  have hd := fsLarge_stride_pos P
  have h : c-P.gsum<(2*P.t+2)*P.stride := by unfold FSLargePlan.d at hhi;omega
  refine ⟨(Nat.div_lt_iff_lt_mul hd).mpr h,Nat.mod_lt _ hd,?_⟩
  unfold FSLargePlan.auxClass FSLargePlan.activeIndex FSLargePlan.offset
  have he := Nat.div_add_mod (c-P.gsum) P.stride
  rw [mul_comm] at he
  omega

/-- Group IDs 0,1,2 are giants; 3,4 are H,B; 5,6 the two adjusting
classes; each auxiliary class has its own ID 7+c. -/
def FSLargePlan.group (P : FSLargePlan) (c : ℕ) : ℕ :=
  if c<P.g1 then 0 else if c<P.g1+P.g2 then 1 else if c<P.gsum then 2
  else if P.offset c=P.L then
    if P.activeIndex c<P.t then 3 else if P.activeIndex c<2*P.t then 4
    else if P.activeIndex c=2*P.t then 5 else 6
  else 7+c

def FSLargePlan.compRow (P : FSLargePlan) (K N a : ℕ) : ℕ :=
  if a<2*P.t then
    if (if a<P.t then a else a-P.t)<P.t/2 then 2*(N-K) else N-K
  else if a=2*P.t then (P.cut1*K)%N else (P.cut2*K)%N

def FSLargePlan.phase (P : FSLargePlan) (K N g : ℕ) : ℕ :=
  if g<7 then 0 else if P.compRow K N (P.activeIndex (g-7))=1 then 2 else 1

def FSLargePlan.reflection (_P : FSLargePlan) (g : ℕ) : Bool := decide (g=4)

/-- Recover raw key from the local reflected key, and select the separated
extreme part for H/B. -/
def FSLargePlan.extreme (P : FSLargePlan) (N g l : ℕ) : Prop :=
  let raw := if g=4 then P.d*N-1-l else l
  let lev := raw/P.d
  let c := P.d-1-raw%P.d
  let a := P.activeIndex c
  lev=N-1 ∨ (lev=N-2 ∧ (if g=4 then a-P.t else a)<P.t/2)

instance (P : FSLargePlan) (N g l : ℕ) : Decidable (P.extreme N g l) := by
  unfold FSLargePlan.extreme
  infer_instance

def FSLargePlan.piece (P : FSLargePlan) (N g l : ℕ) : ℕ :=
  if g=0 then 1 else if g=1 then 6 else if g=2 then 10
  else if g=3 then if P.extreme N g l then 11 else if P.reversed then 8 else 3
  else if g=4 then if P.extreme N g l then 0 else if P.reversed then 3 else 8
  else if g=5 then if l/P.d<P.cut1 then 2 else 4
  else if g=6 then if l/P.d<P.cut2 then 7 else 9
  else 5

def FSLargePlan.orderData (P : FSLargePlan) (K N : ℕ) : FSLargeOrderData :=
  ⟨P.group,P.phase K N,P.reflection,P.piece N⟩

noncomputable def FSLargePlan.ranks (P : FSLargePlan) (K N : ℕ) : ℕ→ℕ :=
  fsLRank (P.orderData K N) P.d K N

theorem fsLarge_d_ge (P : FSLargePlan) (ht : 2≤P.t) : 6≤P.d := by
  have H := Nat.mul_le_mul_left (2*P.t+2) (Nat.succ_le_of_lt (fsLarge_stride_pos P))
  simp only [Nat.mul_one] at H
  unfold FSLargePlan.d
  omega

theorem fsLarge_group_bound (P : FSLargePlan) {N c : ℕ} (ht : 2≤P.t) (hN : 3≤N) (hc : c<P.d) :
    P.group c<P.d*N := by
  have H := fsLarge_d_ge P ht
  have H' := Nat.mul_le_mul_left P.d hN
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_zero] at H'
  unfold FSLargePlan.group
  split_ifs <;> omega

theorem fsLarge_rank_order (P : FSLargePlan) {K N : ℕ} (ht : 2≤P.t) (hN : 3≤N)
    (hc : Nat.Coprime K N) : RankOrder (P.d*N) (P.ranks K N) := by
  apply fsLRank_order (by have := fsLarge_d_ge P ht;omega) (by omega) hc
  intro c hc'
  exact fsLarge_group_bound P ht hN hc'

theorem fsLarge_group_active (P : FSLargePlan) (a : ℕ) :
    P.group (P.activeClass a)=if a<P.t then 3 else if a<2*P.t then 4 else if a=2*P.t then 5 else 6 := by
  have H : P.gsum≤P.activeClass a := by unfold FSLargePlan.activeClass;omega
  have H1 : ¬P.activeClass a<P.g1 := by unfold FSLargePlan.gsum at H;omega
  have H2 : ¬P.activeClass a<P.g1+P.g2 := by unfold FSLargePlan.gsum at H;omega
  simp [FSLargePlan.group,H1,H2,not_lt_of_ge H,fsLarge_active_offset,fsLarge_active_index]

theorem fsLarge_group_aux (P : FSLargePlan) {a s : ℕ} (hs : s<P.stride) (hL : s≠P.L) :
    P.group (P.auxClass a s)=7+P.auxClass a s := by
  have H : P.gsum≤P.auxClass a s := by unfold FSLargePlan.auxClass;omega
  have H1 : ¬P.auxClass a s<P.g1 := by unfold FSLargePlan.gsum at H;omega
  have H2 : ¬P.auxClass a s<P.g1+P.g2 := by unfold FSLargePlan.gsum at H;omega
  simp [FSLargePlan.group,H1,H2,not_lt_of_ge H,fsLarge_aux_offset P hs,hL]

theorem fsLarge_phase_aux (P : FSLargePlan) {K N a s : ℕ} (hs : s<P.stride) (hL : s≠P.L) :
    P.phase K N (P.group (P.auxClass a s))=if P.compRow K N a=1 then 2 else 1 := by
  rw [fsLarge_group_aux P hs hL]
  unfold FSLargePlan.phase
  rw [ite_eq_right (by omega : ¬7+P.auxClass a s<7),Nat.add_sub_cancel_left,fsLarge_aux_index P hs]

theorem fsLarge_aux_phase_ne (P : FSLargePlan) {K N a s : ℕ} (hs : s<P.stride) (hL : s≠P.L) :
    P.phase K N (P.group (P.auxClass a s))≠0 ∧
    P.phase K N (P.group (P.auxClass a s))≠P.compRow K N a := by
  rw [fsLarge_phase_aux P hs hL]
  split_ifs <;> omega

end LSZTightCycles.GeneralCycle
