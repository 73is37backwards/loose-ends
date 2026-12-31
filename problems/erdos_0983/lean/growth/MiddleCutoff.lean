module
public import problems.erdos_0983.lean.growth.PolyNumeric
public import problems.erdos_0983.lean.growth.PolyParams
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem middle_cutoff_eventual {b β γ:ℝ}
    (hb:1/3<b) (hβ:0<β) (hγ:0<γ) (hβB:1-2*b<β) (hγB:1/2-b<γ) (C:ℕ) :
    ∀ᶠ n in atTop,
    let B:=polyB b n
    let y:=polyY β n
    let J:=polyY γ n
    n<B^3 ∧ n<B^2*y ∧ C*(n.sqrt+1)<B*J := by
  obtain ⟨hB,hBL⟩:=poly_power_floor_scale (show 0<b by linarith)
  obtain ⟨hy,hYL⟩:=poly_power_floor_scale hβ
  obtain ⟨hJ,hJL⟩:=poly_power_floor_scale hγ
  let B:=polyB b
  let y:=polyY β
  let J:=polyY γ
  change (∀ᶠ n in atTop,2≤B n) at hB
  change (∀ᶠ n in atTop,2≤y n) at hy
  change (∀ᶠ n in atTop,2≤J n) at hJ
  change Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b) at hBL
  change Tendsto (fun n=>log (y n:ℝ)/X n) atTop (𝓝 β) at hYL
  change Tendsto (fun n=>log (J n:ℝ)/X n) atTop (𝓝 γ) at hJL
  have hB0 : ∀ᶠ n in atTop,0<(B n:ℝ) := hB.mono (fun n h=>by exact_mod_cast (show 0<B n by omega))
  have hy0 : ∀ᶠ n in atTop,0<(y n:ℝ) := hy.mono (fun n h=>by exact_mod_cast (show 0<y n by omega))
  have hJ0 : ∀ᶠ n in atTop,0<(J n:ℝ) := hJ.mono (fun n h=>by exact_mod_cast (show 0<J n by omega))
  have hn0 : ∀ᶠ n:ℕ in atTop,0<(n:ℝ) := by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn; exact_mod_cast hn
  have h3 := poly_log_lt (show (1:ℝ)<(3:ℕ)*b by norm_num; linarith) hn0
    (hB0.mono (fun _ h=>by positivity)) poly_log_n (poly_log_pow 3 hBL)
  have h2y := poly_log_mul (f:=fun n=>(B n:ℝ)^2) (g:=fun n=>(y n:ℝ))
    (hB0.mono (fun _ h=>by positivity)) hy0 (poly_log_pow 2 hBL) hYL
  have h2 := poly_log_lt (show (1:ℝ)<(2:ℕ)*b+β by norm_num; linarith)
    hn0 ((hB0.and hy0).mono (fun _ h=>by have := h.1; have := h.2; positivity)) poly_log_n h2y
  have hBJ := poly_log_mul (f:=fun n=>(B n:ℝ)) (g:=fun n=>(J n:ℝ)) hB0 hJ0 hBL hJL
  have hBJ2 := poly_log_pow 2 hBJ
  let c:ℝ:=4*((C:ℝ)+1)^2
  have hc : 0<c := by dsimp [c]; positivity
  have hcN := poly_log_mul (f:=fun _=>c) (g:=fun n=>(n:ℝ))
    (Eventually.of_forall (fun _=>hc)) hn0 (poly_log_const _) poly_log_n
  have hBJlarge := poly_log_lt (show 0+1<(2:ℕ)*(b+γ) by norm_num; linarith)
    (hn0.mono (fun _ h=>by positivity)) ((hB0.and hJ0).mono (fun _ h=>by have := h.1; have := h.2; positivity)) hcN hBJ2
  filter_upwards [h3,h2,hBJlarge,eventually_gt_atTop (0:ℕ)] with n h3 h2 hlarge hn
  have h3N : n<(B n)^3 := by exact_mod_cast h3
  have h2N : n<(B n)^2*y n := by exact_mod_cast h2
  have hs : n.sqrt^2≤n := Nat.sqrt_le' n
  have hs1 : 1≤n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hC : (C*(n.sqrt+1))^2≤4*(C+1)^2*n := by
    have H : C*(n.sqrt+1)≤2*(C+1)*n.sqrt := by
      calc
        _≤C*(2*n.sqrt) := Nat.mul_le_mul_left _ (by omega)
        _≤2*(C+1)*n.sqrt := by nlinarith
    have J := Nat.pow_le_pow_left H 2
    have K := Nat.mul_le_mul_left (4*(C+1)^2) hs
    nlinarith only [J,K]
  have hCN : 4*(C+1)^2*n<(B n*J n)^2 := by
    exact_mod_cast (show 4*((C:ℝ)+1)^2*n<((B n:ℝ)*(J n:ℝ))^2 from hlarge)
  have hlt : C*(n.sqrt+1)<B n*J n := by
    by_contra! h
    have H := Nat.pow_le_pow_left h 2
    omega
  exact ⟨h3N,h2N,hlt⟩

#print axioms middle_cutoff_eventual
end Erdos983Intermediate.Growth
