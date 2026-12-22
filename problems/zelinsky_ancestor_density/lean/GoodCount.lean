module

public import problems.zelinsky_ancestor_density.lean.HRCount
public import problems.zelinsky_ancestor_density.lean.WeightsArithmetic

@[expose] public section

open Finset Real
namespace ZelinskyAncestor
theorem count_good (F : Finset ℕ) (X C0 C1 : ℝ) (I : Finset ℕ) (B : ℕ) (D : ℕ→ℕ)
    (hHR : HR C0 C1) (hx : 4≤X) (hD : ∀ e, 0 < D e)
    (hloglog : 0≤Real.log (Real.log X/2)+C1)
    (hF : ∀ n∈F, (n:ℝ)≤X ∧ ∃ e∈I, ∃ v∈Icc 1 B,
      D e∣v ∧ ((2:ℝ)^e*(v:ℝ)^2)^2≤X ∧
      ∃ u:ℕ, 1 < u ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=2^e*v^2*u) :
    (F.card:ℝ)≤4*C0*X/Real.log X*
      ∑ e∈I, (1/2:ℝ)^e/(D e:ℝ)^2*
        (∑ r∈range e, (Real.log (Real.log X)+C1)^r/(r.factorial:ℝ)) := by
  classical
  let G (e v : ℕ) := F.filter (fun n:ℕ => (n:ℝ)≤X ∧ ((2:ℝ)^e*(v:ℝ)^2)^2≤X ∧
      ∃ u:ℕ, 1 < u ∧ Squarefree u ∧ u.primeFactors.card≤e ∧ n=2^e*v^2*u)
  let V (e : ℕ) := (Icc 1 B).filter (fun v=> D e∣v)
  have hsub : F⊆I.biUnion (fun e => (V e).biUnion (G e)) := by
    intro n hn
    obtain ⟨hnX,e,he,v,hv,hd,hsize,u,hu,hs,hc,hn'⟩ := hF n hn
    exact mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hv,hd⟩,
      mem_filter.mpr ⟨hn,hnX,hsize,u,hu,hs,hc,hn'⟩⟩⟩
  have hc : F.card≤∑ e∈I, ∑ v∈V e, (G e v).card :=
    ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum (fun e _=>card_biUnion_le))
  have hcR : (F.card:ℝ)≤∑ e∈I, ∑ v∈V e, ((G e v).card:ℝ) := by exact_mod_cast hc
  have hLX : 0 < Real.log X := Real.log_pos (by linarith)
  have hC0 := hHR.1
  have hLC : 0≤Real.log (Real.log X)+C1 := hloglog.trans (by
    linarith [Real.log_le_log (show 0 < Real.log X/2 by positivity) (show Real.log X/2≤Real.log X by linarith)])
  let P (e : ℕ) := ∑ r∈range e, (Real.log (Real.log X)+C1)^r/(r.factorial:ℝ)
  have hP (e : ℕ) : 0≤P e := sum_nonneg (fun _ _ => by positivity)
  have hG (e v : ℕ) (hv : v∈V e) :
      ((G e v).card:ℝ)≤(2*C0*X/Real.log X)*((1/2:ℝ)^e)*P e/(v:ℝ)^2 := by
    have hv1 := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hvp : 0 < v := by omega
    by_cases hEmpty : G e v=∅
    · simp [hEmpty]
      positivity
    obtain ⟨n,hn⟩ := nonempty_iff_ne_empty.mpr hEmpty
    have hsize := (mem_filter.mp hn).2.2.1
    let m : ℕ := 2^e*v^2
    have hm : 0 < m := by dsimp [m]; positivity
    have hmp : (0:ℝ) < m := by exact_mod_cast hm
    let Y := X/(m:ℝ)
    have hXY : X=(m:ℝ)*Y := by dsimp [Y];field_simp
    have hYp : 0 < Y := by dsimp [Y]; positivity
    have hYm : (m:ℝ)≤Y := by
      apply (le_div_iff₀ hmp).2
      have hh : (m:ℝ)^2≤X := by simpa [m] using hsize
      nlinarith
    have hYX : Y≤X := by
      apply div_le_self (by linarith)
      exact_mod_cast hm
    have hY : 2≤Y := by nlinarith
    have hlog : Real.log X/2≤Real.log Y := by
      rw [hXY,Real.log_mul hmp.ne' hYp.ne']
      linarith [Real.log_le_log hmp hYm]
    have hlogY : 0≤Real.log (Real.log Y)+C1 := hloglog.trans (by
      linarith [Real.log_le_log (show 0 < Real.log X/2 by positivity) hlog])
    have hh := card_kernel_hr (G e v) X Y m e C0 C1 hHR hm hY hXY hYX hlog hlogY (by
      intro k hk
      obtain ⟨_,hkX,_,u,hu,hs,hc,hval⟩ := mem_filter.mp hk
      exact ⟨hkX,u,hu,hs,hc,hval⟩)
    apply hh.trans_eq
    dsimp [Y,m]
    push_cast
    rw [div_pow]
    ring
  apply hcR.trans
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  calc
    _ ≤ ∑ v∈V e, (2*C0*X/Real.log X)*((1/2:ℝ)^e)*P e/(v:ℝ)^2 :=
      sum_le_sum (fun v hv=>hG e v hv)
    _ = (2*C0*X/Real.log X)*((1/2:ℝ)^e)*P e*(∑ v∈V e,1/(v:ℝ)^2) := by
      simp only [div_eq_mul_inv,one_mul]
      exact (mul_sum (V e) _ _).symm
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (sum_inv_sq_multiples B (D e) (hD e)) (by positivity)).trans_eq
      dsimp [P]
      ring
#print axioms count_good
end ZelinskyAncestor
