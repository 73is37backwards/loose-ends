module

public import problems.zelinsky_ancestor_density.lean.Count
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Finset
namespace ZelinskyAncestor
open Real
noncomputable def Qset (Y : ℝ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊Y⌋₊).filter (fun u => Squarefree u ∧ u.primeFactors.card=j)

def HR (C0 C1 : ℝ) : Prop :=
  0 < C0 ∧ 0 < C1 ∧ ∀ (Y : ℝ) (j : ℕ), 2≤Y → 0 < j →
    ((Qset Y j).card:ℝ)≤C0*Y/Real.log Y*(Real.log (Real.log Y)+C1)^(j-1)/((j-1).factorial:ℝ)

theorem card_kernel_fiber (F : Finset ℕ) (X Y : ℝ) (m e : ℕ)
    (hm : 0 < m) (hY : 0≤Y) (hXY : X=(m:ℝ)*Y)
    (hF : ∀ n∈F, (n:ℝ)≤X ∧ ∃ u:ℕ, 1 < u ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=m*u) :
    (F.card:ℝ) ≤ ∑ r∈range e, ((Qset Y (r+1)).card:ℝ) := by
  classical
  let G (r : ℕ) := (Qset Y (r+1)).image (fun u=>m*u)
  have hsub : F⊆(range e).biUnion G := by
    intro n hn
    obtain ⟨hnX,u,hu1,hs,hc,rfl⟩ := hF n hn
    have hcpos : 0 < u.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hu1)
    let r := u.primeFactors.card-1
    have hr : r < e := by dsimp [r]; omega
    refine mem_biUnion.mpr ⟨r,mem_range.mpr hr,mem_image.mpr ⟨u,?_,rfl⟩⟩
    unfold Qset
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,?_⟩,hs,by dsimp [r]; omega⟩
    apply (Nat.le_floor_iff hY).2
    rw [Nat.cast_mul,hXY] at hnX
    exact le_of_mul_le_mul_left hnX (by exact_mod_cast hm)
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hh : F.card≤∑ r∈range e, (Qset Y (r+1)).card :=
    hcard.trans (sum_le_sum (fun r _ => card_image_le))
  exact_mod_cast hh

/-- The good-fiber estimate, directly from Hardy--Ramanujan. -/
theorem card_kernel_hr (F : Finset ℕ) (X Y : ℝ) (m e : ℕ)
    (C0 C1 : ℝ) (hHR : HR C0 C1)
    (hm : 0 < m) (hY : 2≤Y) (hXY : X=(m:ℝ)*Y)
    (hx : Y≤X) (hlog : Real.log X/2≤Real.log Y)
    (hlogY : 0≤Real.log (Real.log Y)+C1)
    (hF : ∀ n∈F, (n:ℝ)≤X ∧ ∃ u:ℕ, 1 < u ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=m*u) :
    (F.card:ℝ)≤2*C0*Y/Real.log X*
      ∑ r∈range e, (Real.log (Real.log X)+C1)^r/(r.factorial:ℝ) := by
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hmon : Real.log (Real.log Y)+C1≤Real.log (Real.log X)+C1 :=
    add_le_add (Real.log_le_log hlogYpos (Real.log_le_log (by linarith) hx)) le_rfl
  have hcnt := card_kernel_fiber F X Y m e hm (by linarith) hXY hF
  apply hcnt.trans
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h := hHR.2.2 Y (r+1) hY (by omega)
  simp only [Nat.add_sub_cancel] at h
  apply h.trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : 0 < C0 := hHR.1
  apply mul_le_mul _ (pow_le_pow_left₀ hlogY hmon _) (pow_nonneg hlogY _) (by positivity)
  rw [div_le_div_iff₀ hlogYpos hlogXpos]
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0≤2*C0*Y by positivity)]
#print axioms card_kernel_hr
end ZelinskyAncestor
