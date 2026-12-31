module
public import problems.erdos_0983.lean.growth.WeightBridge
public import problems.erdos_0983.lean.growth.GrowthBad
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

noncomputable def upperB (n : ℕ) : ℕ := ⌊exp (3/5*X n)⌋₊
noncomputable def upperM (S : ℕ→ℝ) (n : ℕ) : ℕ := ⌊exp (X n-S n-3*L n)⌋₊

theorem upper_numeric_gates {n t y : ℕ} {S : ℝ}
    (hn : 0<n) (hy : 1≤y) (hX : 1000≤X n)
    (hS : S≤X n/20) (hL : L n≤X n/100)
    (hY : log (y:ℝ)≤X n/100)
    (ht : (t:ℝ)=exp (X n-S))
    (hBfloor : exp (3/5*X n)/2≤(upperB n:ℝ))
    (hMfloor : exp (X n-S-3*L n)/2≤(⌊exp (X n-S-3*L n)⌋₊:ℝ))
    (hJ : ((Nat.log 2 n+1:ℕ):ℝ)≤exp (2*L n))
    (hpnt : (9/10:ℝ)*n≤(n.primeCounting:ℝ)*X n) :
    let B := upperB n
    let m := ⌊exp (X n-S-3*L n)⌋₊
    0<B ∧ B≤n ∧ 0<m ∧
    (2*y+3)*(n/B)^2≤t/4 ∧ m*(Nat.log 2 n+1)≤t/4 ∧ 4*B≤m ∧
    4*y+4<t/4 ∧ 4*y+4≤n.primeCounting ∧ X n-S-3*L n-log 2≤log (m:ℝ) := by
  dsimp only
  let B := upperB n
  let m := ⌊exp (X n-S-3*L n)⌋₊
  let x := X n
  let l := L n
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hyR : 1≤(y:ℝ) := by exact_mod_cast hy
  have hy0 : 0<(y:ℝ) := by linarith
  have hx : 0<x := by dsimp [x]; linarith
  have hnexp : exp x=(n:ℝ) := Real.exp_log hnR
  have hlexp : exp l=x := Real.exp_log hx
  have hX' : 1000≤x := hX
  have hS' : S≤x/20 := hS
  have hL' : l≤x/100 := hL
  have hY' : (y:ℝ)≤exp (x/100) := by
    rw [←Real.exp_log hy0]
    exact Real.exp_le_exp.mpr hY
  have hBup : (B:ℝ)≤exp (3/5*x) := Nat.floor_le (by positivity)
  have hBlo : exp (11/20*x)≤(B:ℝ) := by
    apply le_trans _ hBfloor
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hBpos : 0<B := by exact_mod_cast (exp_pos _).trans_le hBlo
  have hBn : B≤n := by
    exact_mod_cast (hBup.trans (hnexp ▸ Real.exp_le_exp.mpr (by linarith : 3/5*x≤x)))
  have hMup : (m:ℝ)≤exp (x-S-3*l) := Nat.floor_le (by positivity)
  have hMlo : exp (9/10*x)≤(m:ℝ) := by
    apply le_trans _ hMfloor
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hmpos : 0<m := by exact_mod_cast (exp_pos _).trans_le hMlo
  have htlo : exp (19/20*x)≤(t:ℝ) := by rw [ht]; exact Real.exp_le_exp.mpr (by linarith)
  have hdiv : ((n/B:ℕ):ℝ)≤exp (9/20*x) := by
    apply Nat.cast_div_le.trans
    have HB : (0:ℝ)<B := by exact_mod_cast hBpos
    apply (div_le_iff₀ HB).mpr
    calc
      _ = exp x := hnexp.symm
      _ = exp (9/20*x)*exp (11/20*x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBlo (by positivity)
  have hj : ((2*y+3:ℕ):ℝ)≤exp (3/100*x) := by
    calc
      _ ≤ 5*(y:ℝ) := by push_cast; linarith
      _ ≤ 5*exp (x/100) := by gcongr
      _ ≤ exp (3/100*x) := by
        rw [←Real.exp_log (by norm_num : (0:ℝ)<5),←Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have hhigh : (2*y+3)*(n/B)^2≤t/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have H : ((2*y+3:ℕ):ℝ)*((n/B:ℕ):ℝ)^2*4≤(t:ℝ) := by
      calc
        _ ≤ exp (3/100*x)*(exp (9/20*x))^2*4 := by gcongr
        _ = exp (93/100*x+log 4) := by
          rw [← Real.exp_nat_mul,← Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_add]
          congr 1
          norm_num
          ring
        _ ≤ exp (19/20*x) := Real.exp_le_exp.mpr (by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
        _ ≤ _ := htlo
    exact_mod_cast H
  have hbands : m*(Nat.log 2 n+1)≤t/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have H : (m:ℝ)*((Nat.log 2 n+1:ℕ):ℝ)*4≤t := by
      calc
        _ ≤ exp (x-S-3*l)*exp (2*l)*4 := by gcongr
        _ = exp (x-S-l+log 4) := by
          rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_add]
          congr 2
          ring
        _ ≤ exp (x-S) := Real.exp_le_exp.mpr (by
          have H : log (4:ℝ)≤l := (Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤x by linarith))
          linarith)
        _ = _ := ht.symm
    exact_mod_cast H
  have hlabel : 4*B≤m := by
    have H : 4*(B:ℝ)≤m := by
      calc
        _ ≤ 4*exp (3/5*x) := by gcongr
        _ = exp (log 4+3/5*x) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
        _ ≤ exp (9/10*x) := Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
        _ ≤ _ := hMlo
    exact_mod_cast H
  have hR : ((4*y+4+1:ℕ):ℝ)≤exp (1/20*x) := by
    calc
      _ ≤ 9*(y:ℝ) := by push_cast; linarith
      _ ≤ 9*exp (x/100) := by gcongr
      _ = exp (log 9+x/100) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<9)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)])
  have hR' : 4*y+4<t/4 := by
    have H : (4*y+4+1)*4≤t := by
      have H' : ((4*y+4+1:ℕ):ℝ)*4≤t := by
        calc
          _ ≤ exp (1/20*x)*4 := by gcongr
          _ = exp (1/20*x+log 4) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<4)]
          _ ≤ exp (19/20*x) := Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
          _ ≤ _ := htlo
      exact_mod_cast H'
    exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr H
  have hrn : 4*y+4≤n.primeCounting := by
    have H : ((4*y+4:ℕ):ℝ)*x≤(9/10:ℝ)*n := by
      calc
        _ ≤ exp (1/20*x)*exp l := by
          rw [hlexp]
          apply mul_le_mul_of_nonneg_right _ hx.le
          have H : ((4*y+4:ℕ):ℝ)≤((4*y+4+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ (4*y+4))
          exact H.trans hR
        _ = exp (1/20*x+l) := by rw [←Real.exp_add]
        _ ≤ exp (log (9/10)+x) := Real.exp_le_exp.mpr (by
          have HH : -(1:ℝ)≤log (9/10) := by
            have J := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(9/10)⁻¹)
            rw [Real.log_inv] at J
            norm_num at J
            linarith
          linarith)
        _ = _ := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<9/10),hnexp]
    have H' := H.trans hpnt
    exact_mod_cast (le_of_mul_le_mul_right H' hx)
  have hMlog : x-S-3*l-log 2≤log (m:ℝ) := by
    have H := Real.log_le_log (by positivity : 0<exp (x-S-3*l)/2) hMfloor
    rw [Real.log_div (by positivity) (by norm_num),Real.log_exp] at H
    exact H
  exact ⟨hBpos,hBn,hmpos,hhigh,hbands,hlabel,hR',hrn,hMlog⟩

end Erdos983Intermediate.Growth
