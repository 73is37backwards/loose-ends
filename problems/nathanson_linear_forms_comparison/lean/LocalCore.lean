module

public import problems.nathanson_linear_forms_comparison.lean.FiniteLocal
public import problems.nathanson_linear_forms_comparison.lean.Moments
public import problems.nathanson_linear_forms_comparison.lean.LocalNumerics
public import problems.nathanson_linear_forms_comparison.lean.CRT

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
local instance localCoreDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Field-level endpoint given the remaining numerical budget; all algebra,
event counting and deletion are combined here. -/
theorem local_core_from_root_numbers {h p L : ℕ} (hh : 3≤h) (hp : p.Prime)
    (u w : Fin h→ℤ)
    (hu : ∀ i,(u i : ZMod p)≠0) (hw : ∀ i,(w i : ZMod p)≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : ZMod p), ¬∀ i,(w i:ZMod p)=c*(u (e i):ZMod p))
    (rb pb : ℝ) (hrb : 0≤rb) (hpb : 0≤pb)
    (hq0 : 0≤(Nat.nthRoot h p:ℝ)/p)
    (_hq1 : (Nat.nthRoot h p:ℝ)/p≤1)
    (hql : 1/(2:ℝ)^h ≤ (p:ℝ)^(h-1)*((Nat.nthRoot h p:ℝ)/p)^h)
    (hqu : (p:ℝ)^(h-1)*((Nat.nthRoot h p:ℝ)/p)^h≤1)
    (hcard : ∀ U : ℕ,U≤4*h*h → (p:ℝ)^(h-1)/2 ≥ ((h*h+h*U)*p^(h-2):ℕ))
    (hoverlap : (∑ s ∈ Ico 1 h, ((2*h)^(2*h):ℕ)*(p:ℝ)^(2*h-s-2)*
      ((Nat.nthRoot h p:ℝ)/p)^(2*h-s))≤1)
    (hrepeat : ∀ v : ℕ,v<h → 0<v →
      (p:ℝ)^(v-1)*((L:ℝ)*((Nat.nthRoot h p:ℝ)/p))^v≤rb)
    (hpattern : ∀ v R : ℕ,v≤2*(4*h)*h → R≤v → v+4*h≤h*R →
      (p:ℝ)^(v-R)*((L:ℝ)*((Nat.nthRoot h p:ℝ)/p))^v≤pb)
    (hbudget : (p:ℝ)^(h*(4*h)+1)*
        (1-(1/((2:ℝ)^(h+1)*(h.factorial:ℝ)))^2/3)^L +
        (Fintype.card (RepeatPatterns h):ℝ)*rb +
        (p:ℝ)*(Fintype.card (Patterns h (4*h)):ℝ)*pb < 1) :
    ∃ B : Finset (ZMod p),(∀ y,y∈linImage u B) ∧ (1:ZMod p)∉linImage w B := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Nonempty (Fin p) := ⟨⟨0,hp.pos⟩⟩
  let m := Nat.nthRoot h p
  let q : ℝ := (m:ℝ)/p
  let P : Fin p→Prop := fun i => i.val<m
  have hm : m≤p := by
    have hm1 : 1≤m := (Nat.le_nthRoot_iff (by omega)).2 (by simpa using Nat.succ_le_of_lt hp.pos)
    calc
      m = m^1 := (pow_one m).symm
      _ ≤ m^h := Nat.pow_le_pow_right hm1 (by omega)
      _ ≤ p := Nat.pow_nthRoot_le (.inl (by omega))
  have hprob : prob P=q := prob_fin_lt m p hm
  let c : ℝ := 1/((2:ℝ)^(h+1)*(h.factorial:ℝ))
  have hc : 0≤c := by dsimp [c]; positivity
  let f : Fin h→ZMod p := fun i => u i
  let g : Fin h→ZMod p := fun i => w i
  have hu' : ∀ i,f i≠0 := hu
  have hw' : ∀ i,g i≠0 := hw
  have hn' : ∀ (e : Fin h ≃ Fin h) (c : ZMod p), ¬∀ i,g i=c*f (e i) := hn
  have hpCard : Fintype.card (ZMod p)=p := ZMod.card p
  have hmean : ∀ y : ZMod p,∀ U : Finset (ZMod p),U.card≤h*(4*h) →
        c≤∑ S∈avoidingEdges f y U,(prob P)^S.card := by
    intro y U hU
    rw [hprob]
    apply (avoiding_mean_bounds hh f hu' y U q hq0 ?_ ?_ ?_).1
    · rw [hpCard]
      exact hcard U.card (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hU)
    · rwa [hpCard]
    · rwa [hpCard]
  have hsecond : ∀ y : ZMod p,∀ U : Finset (ZMod p),U.card≤h*(4*h) →
        (∑ S∈avoidingEdges f y U,∑ T∈avoidingEdges f y U,
        (prob P)^(S∪T).card)≤3 := by
    intro y U hU
    rw [hprob]
    apply avoiding_second_bound hh f hu' y U q hq0
    · rwa [hpCard]
    · rw [hpCard]
      have hI : Ioo 0 h = Ico 1 h := by ext s; simp; omega
      rw [hI]
      push_cast
      simpa [q,m,Nat.cast_pow,Nat.cast_mul] using hoverlap
  have hrep : ∀ v : ℕ,v<h → 0<v →
      ((Fintype.card (ZMod p):ℝ)^(v-1))*((L:ℝ)*prob P)^v≤rb := by
    simpa [hpCard,hprob,q,m] using hrepeat
  have hpat : ∀ v R : ℕ,v≤2*(4*h)*h → R≤v → v+4*h≤h*R →
      ((Fintype.card (ZMod p):ℝ)^(v-R))*((L:ℝ)*prob P)^v≤pb := by
    simpa [hpCard,hprob,q,m] using hpattern
  have hbud : (Fintype.card (ZMod p):ℝ)^(h*(4*h)+1)*(1-c^2/3)^L+
      (Fintype.card (RepeatPatterns h):ℝ)*rb+
      (Fintype.card (ZMod p):ℝ)*(Fintype.card (Patterns h (4*h)):ℝ)*pb<1 := by
    simpa [hpCard,c] using hbudget
  obtain ⟨B,hB,hBad⟩ := finite_local_from_budgets (r:=4*h) (by omega : 0<h)
    f g hu' hw' hn' P c rb pb hc hrb hpb hmean hsecond hrep hpat hbud
  refine ⟨B,fun y => ?_,?_⟩
  · rw [mem_linImage]
    exact hB y
  · rw [mem_linImage]
    exact hBad

#print axioms local_core_from_root_numbers
end
end NathansonComparison
