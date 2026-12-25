module

public import problems.erdos_0610.lean.Definitions
public import problems.erdos_0610.lean.WeightedCounting

@[expose] public section

noncomputable section
namespace Clique610
open Finset
open scoped BigOperators
variable {V:Type*} [DecidableEq V]

/-- Weighted Markov bound and a padded-subset count give the required Z0 upper
bound. No probability conditioning or entropy theorem is needed. -/
theorem small_mass_bound (G:SimpleGraph V) (R:Finset V) (F:Finset (Finset V))
    (hFR:∀A∈F,A⊆R) (t L:ℕ) (ht:0<t) (hR:R.card≤2^L)
    (f:V→ℝ) (hf:∀x,0<f x ∧ f x≤1)
    (hsmall: ∑ A∈F,(A.card:ℝ)*weight G ((2*t+1:ℕ):ℝ) f A <
      (t:ℝ)*(∑ A∈F,weight G ((2*t+1:ℕ):ℝ) f A)) :
    ((∑ A∈F,weight G ((2*t+1:ℕ):ℝ) f A)≤
      2*(∑ A∈F.filter (fun A=>A.card≤2*t),weight G ((2*t+1:ℕ):ℝ) f A)) ∧
    (∑ A∈F,weight G ((2*t+1:ℕ):ℝ) f A)≤(2:ℝ)^(1+2*t*(L+1)) := by
  let D:ℝ:=((2*t+1:ℕ):ℝ)
  let w:=weight G D f
  let S:=F.filter (fun A:Finset V=>A.card≤2*t)
  let B:=F.filter (fun A:Finset V=>¬ A.card≤2*t)
  have hD:1≤D:=by unfold D; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hn (A:Finset V):0≤w A:=(weight_pos G D (zero_lt_one.trans_le hD) f (fun x=>(hf x).1) A).le
  have hw (A:Finset V): w A≤1 := weight_le_one G D hD f (fun x=>⟨(hf x).1.le,(hf x).2⟩) A
  have he : (∑ A∈S,w A)+(∑ A∈B,w A)=∑A∈F,w A := sum_filter_add_sum_filter_not F (fun A:Finset V=>A.card≤2*t) w
  have htR:0<(t:ℝ):=by exact_mod_cast ht
  have H1 : (2*(t:ℝ))*(∑ A∈B,w A)≤∑A∈B,(A.card:ℝ)*w A := by
    rw [mul_sum]
    apply sum_le_sum
    intro A hA
    have H := Nat.lt_of_not_ge (mem_filter.mp hA).2
    have H' : (2*(t:ℝ))≤(A.card:ℝ) := by exact_mod_cast H.le
    exact mul_le_mul_of_nonneg_right H' (hn A)
  have H2 : (∑ A∈B,(A.card:ℝ)*w A)≤∑A∈F,(A.card:ℝ)*w A :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun A _ _=>mul_nonneg (Nat.cast_nonneg _) (hn A))
  have H3 : (2*(t:ℝ))*(∑ A∈B,w A)<(t:ℝ)*(∑ A∈F,w A) :=
    H1.trans_lt (H2.trans_lt hsmall)
  have H4 : 2*(∑ A∈B,w A)<∑ A∈F,w A := by
    apply (mul_lt_mul_iff_right₀ htR).mp
    nlinarith only [H3]
  have hhalf : (∑ A∈F,w A)≤2*(∑ A∈S,w A) := by linarith only [he,H4]
  refine ⟨hhalf,?_⟩
  have hSsub:S⊆R.powerset.filter (fun A=>A.card≤2*t) := by
    intro A hA
    exact mem_filter.mpr ⟨mem_powerset.mpr (hFR A (mem_filter.mp hA).1),(mem_filter.mp hA).2⟩
  have hSbound : (∑ A∈S,w A)≤(1+(R.card:ℝ))^(2*t) := by
    calc
      _ ≤ ∑ A∈S,(1:ℝ) := sum_le_sum (fun A _=>hw A)
      _ = S.card := by simp
      _ ≤ ((R.powerset.filter (fun A=>A.card≤2*t)).card:ℝ) := by exact_mod_cast card_le_card hSsub
      _ ≤ _ := card_small_subsets_le_pow R (2*t)
  have hR' : (R.card:ℝ)≤(2:ℝ)^L := by exact_mod_cast hR
  have hp : (1:ℝ)≤2^L := one_le_pow₀ (by norm_num)
  have hbase:1+(R.card:ℝ)≤(2:ℝ)^(L+1):=by rw [pow_succ]; linarith only [hp,hR']
  have hb:=pow_le_pow_left₀ (by positivity : 0≤1+(R.card:ℝ)) hbase (2*t)
  calc
    _ ≤ 2*(∑ A∈S,w A) := hhalf
    _ ≤ 2*(1+(R.card:ℝ))^(2*t) := mul_le_mul_of_nonneg_left hSbound (by norm_num)
    _ ≤ 2*((2:ℝ)^(L+1))^(2*t) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by rw [←pow_mul,←pow_succ']; congr 1; ring

end Clique610
#print axioms Clique610.small_mass_bound
