module

public import Mathlib

@[expose] public section
open scoped BigOperators Classical
open Finset
namespace FreimanLocal
noncomputable section

def Walk {V:Type*} (E:V→V→Prop) (p:ℕ→V) : Prop := ∀ n,E (p n) (p (n+1))

def cost {V:Type*} (w:V→V→ℕ) (p:ℕ→V) (n:ℕ) : ℚ := ∑ i∈range n,(w (p i) (p (i+1)):ℚ)

def repeatCycle {V:Type*} {n:ℕ} (f:Fin (n+1)→V) (i:ℕ) : V :=
  f ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩

theorem repeatCycle_period {V:Type*} {n:ℕ} (f:Fin (n+1)→V) (i:ℕ) :
    repeatCycle f (i+(n+1))=repeatCycle f i := by
  simp [repeatCycle]

theorem repeatCycle_walk {V:Type*} {n:ℕ} (E:V→V→Prop) (f:Fin (n+1)→V)
    (h:∀ i < n+1,E (repeatCycle f i) (repeatCycle f (i+1))) : Walk E (repeatCycle f) := by
  intro i
  have H := h (i%(n+1)) (Nat.mod_lt _ (by omega))
  simpa [repeatCycle,Nat.add_mod] using H

theorem walk_repeat {V:Type*} [Fintype V] {E:V→V→Prop} {p:ℕ→V} (_hp:Walk E p) :
    ∃ i j:ℕ,i < j ∧ j≤Fintype.card V ∧ p i=p j := by
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i:Fin (Fintype.card V+1)=>p i.val) (by simp)
  have hn : i.val≠j.val := fun h=>hij (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨i.val,j.val,h,by omega,heq⟩
  · exact ⟨j.val,i.val,h,by omega,heq.symm⟩

theorem extract_cycle {V:Type*} {E:V→V→Prop} {p:ℕ→V} (hp:Walk E p)
    {i j:ℕ} (hij:i < j) (he:p i=p j) :
    ∃ f:Fin ((j-i-1)+1)→V, Walk E (repeatCycle f) ∧
      ∀ r < j-i, repeatCycle f r=p (i+r) ∧ repeatCycle f (r+1)=p (i+r+1) := by
  let f : Fin ((j-i-1)+1)→V := fun r=>p (i+r.val)
  have hL : j-i-1+1=j-i := by omega
  have hmatch : ∀ r < j-i, repeatCycle f r=p (i+r) ∧ repeatCycle f (r+1)=p (i+r+1) := by
    intro r hr
    constructor
    · simp [repeatCycle,f,Nat.mod_eq_of_lt (by omega : r < j-i-1+1)]
    · by_cases ht:r+1 < j-i
      · simp [repeatCycle,f,Nat.mod_eq_of_lt (by omega : r+1 < j-i-1+1),Nat.add_assoc]
      · have hh:r+1=j-i-1+1 := by omega
        have hji:i+r+1=j := by omega
        simp [repeatCycle,f,hh,Nat.mod_self,hji,he]
  refine ⟨f, repeatCycle_walk E f ?_,hmatch⟩
  intro r hr
  obtain ⟨ha,hb⟩:=hmatch r (by omega)
  rw [ha,hb]
  simpa [Nat.add_assoc] using hp (i+r)

def eraseLoop {V:Type*} (p:ℕ→V) (i j:ℕ) (r:ℕ) : V :=
  if r < i then p r else p (r+(j-i))

theorem eraseLoop_walk {V:Type*} {E:V→V→Prop} {p:ℕ→V} (hp:Walk E p)
    {i j:ℕ} (hij:i < j) (he:p i=p j) : Walk E (eraseLoop p i j) := by
  intro r
  by_cases hr:r < i
  · by_cases hr':r+1 < i
    · simpa [eraseLoop,hr,hr'] using hp r
    · have hri:r+1=i := by omega
      have hh:i+(j-i)=j := by omega
      simpa [eraseLoop,hr,hri,hh,←he] using hp r
  · have hr':¬r+1 < i := by omega
    simpa [eraseLoop,hr,hr',Nat.add_right_comm r 1 (j-i)] using hp (r+(j-i))

theorem eraseLoop_cost {V:Type*} (w:V→V→ℕ) (p:ℕ→V) {i j n:ℕ}
    (hij:i < j) (hjn:j≤n) (he:p i=p j) :
    cost w p n = cost w (eraseLoop p i j) (n-(j-i)) +
      ∑ r∈range (j-i),(w (p (i+r)) (p (i+r+1)):ℚ) := by
  let L:=j-i
  have h1 : n = i+L+(n-j) := by dsimp [L];omega
  have h2 : n-L=i+(n-j) := by dsimp [L];omega
  unfold cost
  conv_lhs => rw [h1,sum_range_add,sum_range_add]
  rw [h2,sum_range_add]
  have hpre : (∑ r∈range i,(w (eraseLoop p i j r) (eraseLoop p i j (r+1)):ℚ)) =
      ∑ r∈range i,(w (p r) (p (r+1)):ℚ) := by
    apply sum_congr rfl
    intro r hr
    have hr':r < i := mem_range.mp hr
    by_cases h:r+1 < i
    · simp [eraseLoop,hr',h]
    · have hri:r+1=i := by omega
      have hh:i+(j-i)=j := by omega
      simp [eraseLoop,hr',hri,hh,←he]
  have hpost : (∑ r∈range (n-j),(w (eraseLoop p i j (i+r)) (eraseLoop p i j (i+r+1)):ℚ)) =
      ∑ r∈range (n-j),(w (p (i+L+r)) (p (i+L+r+1)):ℚ) := by
    apply sum_congr rfl
    intro r _
    have h : ¬ i+r < i := by omega
    have h' : ¬ i+r+1 < i := by omega
    simp [eraseLoop,h,h',L]
    congr 2 <;> omega
  rw [hpre,hpost]
  ring

def Candidate (V:Type*) (N:ℕ) := Σ n:Fin N,Fin (n.val+1)→V

def candidateWalk {V:Type*} {N:ℕ} (c:Candidate V N) : ℕ→V := repeatCycle c.2

def meanWeight {V:Type*} {N:ℕ} (w:V→V→ℕ) (c:Candidate V N) : ℚ :=
  cost w (candidateWalk c) (c.1.val+1)/(c.1.val+1:ℕ)

theorem finite_mean_cycle {V:Type*} [Fintype V] (E:V→V→Prop) (w:V→V→ℕ)
    (hpos:∀ u v,E u v→0<w u v) (hex:∃ p:ℕ→V,Walk E p) :
    ∃ μ:ℚ,0<μ ∧ ∃ L:ℕ,0<L ∧ L≤Fintype.card V ∧ ∃ p:ℕ→V,
      Walk E p ∧ (∀ i,p (i+L)=p i) ∧ cost w p L=μ*(L:ℚ) ∧
      ∀ q:ℕ→V,Walk E q→∀ n:ℕ, μ*((n:ℚ)-Fintype.card V)≤cost w q n := by
  let N:=Fintype.card V
  let S : Set (Candidate V N) := {c | Walk E (candidateWalk c)}
  have hS : S.Nonempty := by
    obtain ⟨p,hp⟩:=hex
    obtain ⟨i,j,hij,hj,he⟩:=walk_repeat hp
    obtain ⟨f,hf,_⟩:=extract_cycle hp hij he
    exact ⟨⟨⟨j-i-1,by dsimp [N];omega⟩,f⟩,hf⟩
  let : Fintype (Candidate V N) := inferInstanceAs (Fintype (Σ n:Fin N,Fin (n.val+1)→V))
  obtain ⟨c,hc,hmin⟩:=Set.exists_min_image S (meanWeight w) (Set.toFinite _) hS
  let μ:=meanWeight w c
  let L:=c.1.val+1
  let p:=candidateWalk c
  have hL : 0<L := by dsimp [L];omega
  have hLN : L≤N := c.1.isLt
  have hp : Walk E p := hc
  have hcost : 0<cost w p L := by
    unfold cost
    apply sum_pos'
    · intro i _; positivity
    · exact ⟨0,mem_range.mpr hL,by exact_mod_cast hpos _ _ (hp 0)⟩
  have hμ : 0<μ := div_pos hcost (by exact_mod_cast hL)
  have heq : cost w p L=μ*(L:ℚ) := by
    have H : μ=cost w p L/(L:ℚ) := rfl
    exact (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt hL))).mp H |>.symm
  refine ⟨μ,hμ,L,hL,hLN,p,hp,repeatCycle_period c.2,heq,?_⟩
  intro q hq n
  revert q
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq
    by_cases hn : n≤N
    · have hnn : (n:ℚ)≤N := by exact_mod_cast hn
      have H : μ*((n:ℚ)-N)≤0 := mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hnn)
      exact H.trans (sum_nonneg (fun _ _=>by positivity))
    · obtain ⟨i,j,hij,hj,he⟩:=walk_repeat hq
      obtain ⟨f,hf,hm⟩:=extract_cycle hq hij he
      let d : Candidate V N := ⟨⟨j-i-1,by dsimp [N];omega⟩,f⟩
      have hmd : μ ≤ meanWeight w d := hmin d hf
      have hL' : 0 < j-i-1+1 := by omega
      have hmc : μ*((j-i-1+1:ℕ):ℚ)≤cost w (repeatCycle f) (j-i-1+1) :=
        (le_div_iff₀ (by exact_mod_cast hL')).mp hmd
      have hcs : cost w (repeatCycle f) (j-i-1+1) =
          ∑ r∈range (j-i),(w (q (i+r)) (q (i+r+1)):ℚ) := by
        unfold cost
        rw [show j-i-1+1=j-i by omega]
        apply sum_congr rfl
        intro r hr
        rw [(hm r (mem_range.mp hr)).1,(hm r (mem_range.mp hr)).2]
      rw [hcs,show j-i-1+1=j-i by omega] at hmc
      have hjn : j≤n := by dsimp [N] at hn;omega
      have hi := ih (n-(j-i)) (by omega) (eraseLoop q i j) (eraseLoop_walk hq hij he)
      rw [eraseLoop_cost w q hij hjn he]
      have hcast : ((n-(j-i):ℕ):ℚ)+(↑(j-i):ℚ)=n := by exact_mod_cast (Nat.sub_add_cancel (by omega : j-i≤n))
      change μ*((n:ℚ)-N) ≤ _
      have H := congrArg (fun x:ℚ=>μ*x) hcast
      rw [mul_add] at H
      linarith

#print axioms finite_mean_cycle

end
end FreimanLocal

