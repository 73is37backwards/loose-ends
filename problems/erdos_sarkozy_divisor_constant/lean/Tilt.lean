module
public import problems.erdos_sarkozy_divisor_constant.lean.Bernoulli
@[expose] public section
namespace ErdosSarkozySharp
open Finset
open scoped BigOperators

theorem mass_prod {α : Type*} [DecidableEq α] {P U : Finset α}
    (hU:U⊆P) (w:α→ℝ) :
    mass P U w = ∏ p∈P, (if p∈U then w p else 1-w p) := by
  unfold mass
  rw [← prod_filter_mul_prod_filter_not P (fun p=>p∈U) (fun p=>if p∈U then w p else 1-w p)]
  congr 1
  · have H : P.filter (·∈U)=U := by ext p; simp; exact fun h=>hU h
    rw [H]
    apply prod_congr rfl
    intro p hp
    simp [hp]
  · have H : P.filter (·∉U)=P\U := by ext p; simp
    rw [H]
    apply prod_congr rfl
    intro p hp
    simp [(mem_sdiff.mp hp).2]

theorem mass_cost_expectation {α : Type*} [DecidableEq α] (P:Finset α)
    (w cost:α→ℝ) :
    ∑ U∈P.powerset, (∑ p∈U,cost p)*mass P U w = ∑ p∈P,cost p*w p := by
  classical
  calc
    _ = ∑ U∈P.powerset, ∑ p∈P, (if p∈U then cost p*mass P U w else 0) := by
      apply sum_congr rfl
      intro U hU
      rw [←sum_filter,sum_mul]
      have heq : P.filter (fun p=>p∈U)=U := by
        ext p
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨mem_powerset.mp hU h,h⟩⟩
      rw [heq]
    _ = ∑ p∈P, ∑ U∈P.powerset.filter (fun U=>p∈U), cost p*mass P U w := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [←mul_sum]
      congr 1
      simpa using mass_forced (P:=P) (F:={p}) (singleton_subset_iff.mpr hp) w

noncomputable def tilted (F:Finset ℕ) (w:ℕ→ℝ) (p:ℕ) : ℝ :=
  if p∈F then (p:ℝ)*w p/(1+((p:ℝ)-1)*w p) else w p

noncomputable def tiltFactor (F:Finset ℕ) (w:ℕ→ℝ) (p:ℕ) : ℝ :=
  if p∈F then 1+((p:ℝ)-1)*w p else 1

theorem tiltFactor_pos {F:Finset ℕ} {w:ℕ→ℝ} {p:ℕ}
    (hp:1≤p) (hw:0≤w p) : 0<tiltFactor F w p := by
  unfold tiltFactor
  split
  · have H : (1:ℝ)≤p := by exact_mod_cast hp
    nlinarith
  · norm_num

theorem tilted_bounds {F:Finset ℕ} {w:ℕ→ℝ} {p:ℕ}
    (hp:1≤p) (hw:0≤w p ∧ w p≤1) : 0≤tilted F w p ∧ tilted F w p≤1 := by
  unfold tilted
  split
  · have H : (1:ℝ)≤p := by exact_mod_cast hp
    have Hpos : 0<1+((p:ℝ)-1)*w p := by nlinarith
    constructor
    · exact div_nonneg (mul_nonneg (by positivity) hw.1) Hpos.le
    · apply (div_le_iff₀ Hpos).mpr
      linarith
  · exact hw

theorem tilt_identity {P U F:Finset ℕ} {w:ℕ→ℝ}
    (hU:U⊆P) (hF:F⊆P) (hp:∀p∈P,1≤p) (hw:∀p∈P,0≤w p ∧ w p≤1) :
    (∏ p∈U∩F,(p:ℝ))*mass P U w =
      (∏ p∈F,(1+((p:ℝ)-1)*w p))*mass P U (tilted F w) := by
  classical
  rw [mass_prod hU,mass_prod hU]
  have h1 : (∏ p∈U∩F,(p:ℝ)) = ∏ p∈P,(if p∈U∩F then (p:ℝ) else 1) := by
    rw [←prod_filter]
    congr 1
    ext p
    simp only [mem_filter,mem_inter]
    exact ⟨fun h=>⟨hU h.1,h⟩,fun h=>h.2⟩
  have h2 : (∏ p∈F,(1+((p:ℝ)-1)*w p)) = ∏ p∈P,tiltFactor F w p := by
    unfold tiltFactor
    rw [←prod_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun h=>⟨hF h,h⟩,fun h=>h.2⟩
  rw [h1,h2,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hpp
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp p hpp
  have Hpos : 0<1+((p:ℝ)-1)*w p := by nlinarith [(hw p hpp).1]
  by_cases hu:p∈U <;> by_cases hf:p∈F <;>
    simp only [Finset.mem_inter,hu,hf,and_true,and_false,ite_true,ite_false,tiltFactor,tilted,one_mul]
  · rw [mul_div_cancel₀ _ Hpos.ne']
  · rw [mul_sub,mul_one,mul_div_cancel₀ _ Hpos.ne']
    ring

theorem mass_cost_cap {α : Type*} [DecidableEq α] (P:Finset α)
    (w cost:α→ℝ) {cap:ℝ} (hc:0<cap) (hw:∀p∈P,0≤w p∧w p≤1)
    (hcost:∀p∈P,0≤cost p) (hmean:∑p∈P,cost p*w p≤cap/2) :
    (1/2:ℝ)≤∑ U∈P.powerset.filter (fun U=>∑ p∈U,cost p≤cap), mass P U w := by
  classical
  let good := P.powerset.filter (fun U=>∑p∈U,cost p≤cap)
  let bad := P.powerset.filter (fun U=>¬(∑p∈U,cost p≤cap))
  have hsplit : (∑U∈good,mass P U w)+∑U∈bad,mass P U w=1 := by
    exact (sum_filter_add_sum_filter_not P.powerset (fun U=>∑p∈U,cost p≤cap) (mass P · w)).trans (mass_total P w)
  have hbad : cap*(∑ U∈bad,mass P U w)≤cap/2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ U∈bad,(∑p∈U,cost p)*mass P U w := by
        apply sum_le_sum
        intro U hU
        have hU' := mem_filter.mp hU
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hU'.2) (mass_nonneg (mem_powerset.mp hU'.1) hw)
      _ ≤ ∑ U∈P.powerset,(∑p∈U,cost p)*mass P U w := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro U hU _
        exact mul_nonneg (sum_nonneg (fun p hp=>hcost p (mem_powerset.mp hU hp))) (mass_nonneg (mem_powerset.mp hU) hw)
      _ ≤ _ := (mass_cost_expectation P w cost).trans_le hmean
  have H : ∑U∈bad,mass P U w≤1/2 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hc
    linarith
  change (1/2:ℝ)≤∑ U∈good,mass P U w
  linarith

#print axioms tilt_identity
#print axioms mass_cost_cap
end ErdosSarkozySharp
