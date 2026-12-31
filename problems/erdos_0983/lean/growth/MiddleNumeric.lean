module
public import problems.erdos_0983.lean.growth.PolyWideGraphNumeric
public import problems.erdos_0983.lean.growth.MiddleMargins
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

def middleU (n:ℕ) : ℕ := 2*(Nat.log 2 n+2)

theorem middle_cell_count_eventual {a:ℝ} {t:ℕ→ℕ} (ha:0<a)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,8*polyM t n*(Nat.log 2 n+2)^2*(middleU n+1)≤t n := by
  obtain ⟨hm,_⟩:=poly_m_scale ha ht
  filter_upwards [hm,ht0,L_tendsto.eventually_ge_atTop 16,upper_J_bound] with n hm ht hL hJ
  have hm0 : 0<(polyM t n:ℝ) := by exact_mod_cast (show 0<polyM t n by omega)
  have htR : 0<(t n:ℝ) := by exact_mod_cast ht
  have hmlog : log (polyM t n:ℝ)≤log (t n:ℝ)-10*L n := by
    have H : (polyM t n:ℝ)≤exp (log (t n:ℝ)-10*L n) := Nat.floor_le (by positivity)
    simpa using Real.log_le_log hm0 H
  have hJlog : log ((Nat.log 2 n+1:ℕ):ℝ)≤2*L n := by
    have H := Real.log_le_log (show 0<((Nat.log 2 n+1:ℕ):ℝ) by positivity) hJ
    simpa using H
  have hind : log ((Nat.log 2 n+2:ℕ):ℝ)≤log 2+2*L n := by
    have H : ((Nat.log 2 n+2:ℕ):ℝ)≤2*((Nat.log 2 n+1:ℕ):ℝ) := by push_cast; linarith
    have J := Real.log_le_log (show 0<((Nat.log 2 n+2:ℕ):ℝ) by positivity) H
    rw [Real.log_mul (by norm_num) (by positivity)] at J
    linarith
  have H : 24*(polyM t n:ℝ)*((Nat.log 2 n+2:ℕ):ℝ)^3≤t n := by
    apply (Real.log_le_log_iff (by positivity) htR).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hm0.ne',Real.log_pow]
    norm_num
    push_cast at hind
    linarith only [hmlog,hind,Real.log_le_sub_one_of_pos (show (0:ℝ)<24 by norm_num),
      Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),hL]
  have Hnat : 24*polyM t n*(Nat.log 2 n+2)^3≤t n := by exact_mod_cast H
  calc
    _≤8*polyM t n*(Nat.log 2 n+2)^2*(3*(Nat.log 2 n+2)) := by gcongr; unfold middleU; omega
    _=24*polyM t n*(Nat.log 2 n+2)^3 := by ring
    _≤_ := Hnat

theorem middle_row_numeric_eventual {a b β η:ℝ} {t:ℕ→ℕ} {l:ℕ}
    (ha:0<a) (hb:0<b) (hb1:b<1) (hβ:0<β) (hη:0<η)
    (hβα:β<b) (hba:b+2*η<a) (hl:1<η*(l:ℝ))
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,
    let y:=polyY β n
    let B:=polyB b n
    let D:=polyGraphD η n
    let m:=polyM t n
    let R:=polyR β l n
    2≤y ∧ 0<B ∧ B≤n ∧ y≤B ∧ 0<m ∧ 0<D ∧ 4*B≤m ∧
    4*(B+1)<(D/2)^l ∧ D*(B+1)+R+(4*l+2)<m ∧
    4*middleU n≤y/2 ∧ 4*l+2≤y ∧ R+(4*l+2)≤2*D*y := by
  let y:=polyY β
  let B:=polyB b
  let D:=polyGraphD η
  let m:=polyM t
  let R:=polyR β l
  obtain ⟨hy,hYL⟩:=poly_power_floor_scale hβ
  obtain ⟨hB,hBL⟩:=poly_power_floor_scale hb
  obtain ⟨hD,hDL⟩:=poly_power_floor_scale hη
  obtain ⟨hm,hML⟩:=poly_m_scale ha ht
  change (∀ᶠ n in atTop,2≤y n) at hy
  change (∀ᶠ n in atTop,2≤B n) at hB
  change (∀ᶠ n in atTop,2≤D n) at hD
  change (∀ᶠ n in atTop,2≤m n) at hm
  change Tendsto (fun n=>log (m n:ℝ)/X n) atTop (𝓝 a) at hML
  change Tendsto (fun n=>log (y n:ℝ)/X n) atTop (𝓝 β) at hYL
  change Tendsto (fun n=>log (B n:ℝ)/X n) atTop (𝓝 b) at hBL
  change Tendsto (fun n=>log (D n:ℝ)/X n) atTop (𝓝 η) at hDL
  have hy0 : ∀ᶠ n in atTop,0<(y n:ℝ) := hy.mono (fun _ h=>by exact_mod_cast (show 0<y _ by omega))
  have hB0 : ∀ᶠ n in atTop,0<(B n:ℝ) := hB.mono (fun _ h=>by exact_mod_cast (show 0<B _ by omega))
  have hB1 : ∀ᶠ n in atTop,1≤(B n:ℝ) := hB.mono (fun _ h=>by exact_mod_cast (show 1≤B _ by omega))
  have hD0 : ∀ᶠ n in atTop,0<(D n:ℝ) := hD.mono (fun _ h=>by exact_mod_cast (show 0<D _ by omega))
  have hm0 : ∀ᶠ n in atTop,0<(m n:ℝ) := hm.mono (fun _ h=>by exact_mod_cast (show 0<m _ by omega))
  have hBplus := poly_log_add_one hB1 hBL
  have hDB := poly_log_mul (f:=fun n=>(D n:ℝ)) (g:=fun n=>(B n:ℝ)+1) hD0
    (Eventually.of_forall (fun _=>by positivity)) hDL hBplus
  have h4DB := poly_log_mul (f:=fun _=>(4:ℝ)) (g:=fun n=>(D n:ℝ)*((B n:ℝ)+1))
      (Eventually.of_forall (fun _=>by norm_num)) (hD0.mono (fun _ h=>by positivity)) (poly_log_const _) hDB
  have hDsmall := poly_log_lt (show 0+(η+b)<a by linarith) (hD0.mono (fun _ h=>by positivity)) hm0 h4DB hML
  have hYB := poly_log_lt hβα hy0 hB0 hYL hBL
  have hBn := poly_log_lt hb1 hB0 (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn; exact_mod_cast hn) hBL poly_log_n
  have hUlog := poly_log_mul (f:=fun _=>(16:ℝ)) (g:=fun n=>((Nat.log 2 n+2:ℕ):ℝ))
    (Eventually.of_forall (fun _=>by norm_num)) (Eventually.of_forall (fun _=>by positivity)) (poly_log_const _) poly_log_index
  have hU := poly_log_lt (show 0+0<β by linarith) (Eventually.of_forall (fun _=>by positivity)) hy0 hUlog hYL
  have hG := poly_graph_wide_eventual ha hβ (show β<a by linarith) hη (show η<a by linarith) hl ht
  have hyM := (poly_y_top hβ).eventually_ge_atTop (4*l+2)
  filter_upwards [hy,hB,hD,hm,hDsmall,hYB,hBn,hU,hG,hyM] with n hy hB hD hm hds hyb hbn hu hG hym
  have hdsN : 4*(D n*(B n+1))<m n := by exact_mod_cast hds
  have hbnN : B n<n := by exact_mod_cast hbn
  have hRdef : R n=8*(4*l+2)*y n := rfl
  change 1≤D n ∧ 2*R n+(4*l+2)≤2*D n*y n ∧
    2*(2*D n+R n+(4*l+2))<m n ∧ 4*n+2<(D n/2)^l ∧ 8*R n≤m n at hG
  have hrM : 4*l+2≤R n := by rw [hRdef]; nlinarith
  have hDirect : D n*(B n+1)+R n+(4*l+2)<m n := by omega
  have h4P : 4*B n≤m n := by
    have H := Nat.mul_le_mul_right (B n+1) (show 4≤4*D n by omega)
    have J := Nat.mul_le_mul_left 4 (show B n≤B n+1 by omega)
    rw [Nat.mul_assoc] at H
    exact (J.trans H).trans hdsN.le
  have hpathN : 4*(B n+1)<(D n/2)^l := by omega
  have huN : 16*(Nat.log 2 n+2)<y n := by exact_mod_cast hu
  have hT : R n+(4*l+2)≤2*D n*y n := by omega
  change 2≤y n ∧ 0<B n ∧ B n≤n ∧ y n≤B n ∧ 0<m n ∧ 0<D n ∧ 4*B n≤m n ∧
    4*(B n+1)<(D n/2)^l ∧ D n*(B n+1)+R n+(4*l+2)<m n ∧
    4*middleU n≤y n/2 ∧ 4*l+2≤y n ∧ R n+(4*l+2)≤2*D n*y n
  exact ⟨hy,by omega,hbnN.le,by exact_mod_cast hyb.le,by omega,by omega,h4P,
    hpathN,hDirect,by unfold middleU; omega,hym,hT⟩

#print axioms middle_cell_count_eventual
#print axioms middle_row_numeric_eventual
end Erdos983Intermediate.Growth
