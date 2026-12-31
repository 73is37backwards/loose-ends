module
public import problems.erdos_0983.lean.growth.PolyParams
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem middle_cost_eventual {β₀ β₁ γ c:ℝ} {l:ℕ}
    (hβ₀:0<β₀) (hβ₁:0<β₁) (hγ:0<γ)
    (hc0:β₀<c) (hc1:γ+β₁<c) :
    ∀ᶠ n in atTop,
      2*polyR β₀ l n+2≤polyY c n ∧
      (2*(polyY γ n+1)+1)*(4*polyR β₁ l n+4)≤polyY c n := by
  have hc : 0<c := hβ₀.trans hc0
  obtain ⟨hcTop,hcL⟩:=poly_power_floor_scale hc
  change (∀ᶠ n in atTop,2≤polyY c n) at hcTop
  change Tendsto (fun n=>log (polyY c n:ℝ)/X n) atTop (𝓝 c) at hcL
  have hc0R : ∀ᶠ n in atTop,0<(polyY c n:ℝ) := hcTop.mono (fun n hn=>by exact_mod_cast (show 0<polyY c n by omega))
  have hR₀pos : ∀ᶠ n in atTop,1≤(polyR β₀ l n:ℝ) := by
    filter_upwards [(poly_y_top hβ₀).eventually_ge_atTop 1] with n hn
    have H : 1≤polyR β₀ l n := by unfold polyR; nlinarith
    exact_mod_cast H
  have hR₁pos : ∀ᶠ n in atTop,1≤(polyR β₁ l n:ℝ) := by
    filter_upwards [(poly_y_top hβ₁).eventually_ge_atTop 1] with n hn
    have H : 1≤polyR β₁ l n := by unfold polyR; nlinarith
    exact_mod_cast H
  have hGpos : ∀ᶠ n in atTop,1≤(polyY γ n:ℝ) :=
    ((poly_y_top hγ).eventually_ge_atTop 1).mono (fun n hn=>by exact_mod_cast hn)
  have hG := (poly_power_floor_scale hγ).2
  change Tendsto (fun n=>log (polyY γ n:ℝ)/X n) atTop (𝓝 γ) at hG
  have hR₀ := poly_log_mul (f:=fun _=>(2:ℝ)) (g:=fun n=>(polyR β₀ l n:ℝ)+1)
    (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _)
    (poly_log_add_one hR₀pos (poly_R_scale hβ₀ l))
  have hR₁ := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(polyR β₁ l n:ℝ)+1)
    (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _)
    (poly_log_add_one hR₁pos (poly_R_scale hβ₁ l))
  have hG2 := poly_log_mul (f:=fun _=>(3:ℝ)) (g:=fun n=>(polyY γ n:ℝ)+1)
    (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _) (poly_log_add_one hGpos hG)
  have hcost1 := poly_log_mul (f:=fun n=>3*((polyY γ n:ℝ)+1)) (g:=fun n=>4*((polyR β₁ l n:ℝ)+1))
    (Eventually.of_forall (fun _=>by positivity)) (Eventually.of_forall (fun _=>by positivity))
    hG2 hR₁
  have hcost0 := poly_log_lt (show 0+β₀<c by linarith) (Eventually.of_forall (fun _=>by positivity)) hc0R hR₀ hcL
  have hcost := poly_log_lt (show (0+γ)+(0+β₁)<c by linarith) (Eventually.of_forall (fun _=>by positivity)) hc0R hcost1 hcL
  filter_upwards [hcost0,hcost] with n h0 h1
  constructor
  · have H : (2*(polyR β₀ l n+1):ℕ)<polyY c n := by exact_mod_cast h0
    omega
  · have H : (3*(polyY γ n+1))*(4*(polyR β₁ l n+1))<polyY c n := by exact_mod_cast h1
    have hEq : 4*(polyR β₁ l n+1)=4*polyR β₁ l n+4 := by ring
    rw [hEq] at H
    exact (Nat.mul_le_mul_right _ (show 2*(polyY γ n+1)+1≤3*(polyY γ n+1) by omega)).trans H.le

#print axioms middle_cost_eventual
end Erdos983Intermediate.Growth
