module
public import problems.erdos_0983.lean.growth.PolyGraphNumeric
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

theorem poly_graph_wide_eventual {t:ℕ→ℕ} {α β η:ℝ} {l:ℕ}
    (ha:0<α) (hβ:0<β) (hβα:β<α) (hη:0<η) (hηa:η<α)
    (hl:1<η*(l:ℝ))
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 α)) :
    ∀ᶠ n in atTop,
    let y := polyY β n
    let m := polyM t n
    let R := polyR β l n
    let D := polyGraphD η n
    1≤D ∧ 2*R+(4*l+2)≤2*D*y ∧ 2*(2*D+R+(4*l+2))<m ∧
      4*n+2<(D/2)^l ∧ 8*R≤m := by
  have hDtop : Tendsto (polyGraphD η) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp (X_tendsto.const_mul_atTop hη))
  have hR0 : ∀ᶠ n in atTop,0<(polyR β l n:ℝ) := by
    filter_upwards [(poly_y_top hβ).eventually_gt_atTop 0] with n hn
    unfold polyR; positivity
  obtain ⟨hm,hML⟩ := poly_m_scale ha ht
  have hm0 : ∀ᶠ n in atTop,0<(polyM t n:ℝ) := hm.mono (fun n h=>by exact_mod_cast (show 0<polyM t n by omega))
  have hR8 : ∀ᶠ n in atTop,8*polyR β l n≤polyM t n := by
    have H := poly_log_mul (f:=fun _=>(8:ℝ)) (g:=fun n=>(polyR β l n:ℝ)) (Eventually.of_forall (fun _=>by norm_num)) hR0 (poly_log_const _) (poly_R_scale hβ l)
    have J := poly_log_lt (show 0+β<α by linarith) (hR0.mono (fun _ h=>by positivity)) hm0 H hML
    filter_upwards [J] with n hn; exact_mod_cast hn.le
  filter_upwards [poly_graph_numeric_eventual ha hβ hβα hη hηa hl ht,
    hDtop.eventually_ge_atTop (9*(4*l+2)),(poly_y_top hβ).eventually_ge_atTop 1,hR8] with n H hD hy hR8
  dsimp only at H ⊢
  refine ⟨H.1,?_,H.2.2.1,H.2.2.2,hR8⟩
  have Rdef : polyR β l n=8*(4*l+2)*polyY β n := rfl
  rw [Rdef]
  have H1 := Nat.mul_le_mul_right (polyY β n) (show 18*(4*l+2)≤2*polyGraphD η n by omega)
  have H2 := Nat.mul_le_mul_left (4*l+2) hy
  nlinarith only [H1,H2]

#print axioms poly_graph_wide_eventual
end Erdos983Intermediate.Growth
