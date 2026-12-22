module

public import problems.zelinsky_ancestor_density.lean.Window
public import problems.zelinsky_ancestor_density.lean.Poisson

@[expose] public section

open Real Nat Finset
namespace ZelinskyAncestor
/-- Weighted arithmetic kernel over a central integer interval.
The rate t^(-18) corresponds to a gain of a factor t^2 over the
naive inverse of the exponent scale t^16. -/
theorem weighted_center (t a b N : ℕ) (l : ℝ) (ht : 2≤t)
    (ha : t^16≤a) (hab : b-a≤t^12) (hl : (t:ℝ)^16≤l)
    (d s : ℕ→ℕ)
    (hdec : ∀ e, 0<d e ∧ e+1=d e*(s e)^2) :
    ∑ e ∈ (range N).filter (fun e => e+1∈Icc a b),
        wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤ 3/(t:ℝ)^18 := by
  let C := (range N).filter (fun e => e+1∈Icc a b)
  let S := C.filter (fun e => d e ≤ t^2)
  let B := C.filter (fun e => ¬d e ≤ t^2)
  have htR : (2:ℝ)≤t := by exact_mod_cast ht
  have htpos : (0:ℝ) < t := by linarith
  have hl2 : 2≤l := by
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ t by linarith) (show 1≤16 by decide)
    exact htR.trans (by simpa using hh.trans hl)
  have hcard : S.card ≤ t^2*(t^4+1) := by
    have hinj : Set.InjOn (fun e:ℕ => e+1) S := by
      intro x _ y _ h
      change x+1=y+1 at h
      omega
    rw [←Finset.card_image_of_injOn hinj]
    apply small_kernel_count t a b (by omega) ha hab
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    have hc := (mem_filter.mp he).1
    have hd := (mem_filter.mp he).2
    have hI := (mem_filter.mp hc).2
    refine ⟨hI,d e,mem_Icc.mpr ⟨(hdec e).1,hd⟩,s e,?_,(hdec e).2⟩
    have hle := (mem_Icc.mp hI).2
    have hs : s e≤e+1 := by
      have hh := (hdec e).1
      have heq := (hdec e).2
      have hsq : s e≤(s e)^2 := by nlinarith
      have hmul : (s e)^2 ≤ d e*(s e)^2 := by nlinarith
      omega
    exact mem_Icc.mpr ⟨Nat.zero_le _,hs.trans hle⟩
  have hW (e : ℕ) : wpm l e≤1/(t:ℝ)^8 := by
    have hs : (t:ℝ)^8≤Real.sqrt l := by
      apply (Real.le_sqrt (by positivity) (by linarith)).2
      calc
        _ = (t:ℝ)^16 := by ring
        _ ≤ _ := hl
    exact (wpm_uniform hl2 e).trans (one_div_le_one_div_of_le (by positivity) hs)
  have hE (e : ℕ) (he : e∈C) : (t:ℝ)^16≤((e+1:ℕ):ℝ) := by
    exact_mod_cast ha.trans (mem_Icc.mp (mem_filter.mp he).2).1
  have hnon (e : ℕ) : 0≤wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) := by
    exact div_nonneg (div_nonneg (wpm_nonneg (by linarith) e) (by positivity)) (by positivity)
  have hS : ∑ e∈S, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤ 2/(t:ℝ)^18 := by
    calc
      _ ≤ ∑ e∈S, 1/(t:ℝ)^24 := by
        apply sum_le_sum
        intro e he
        have hdp : (1:ℝ) ≤ d e := by exact_mod_cast (hdec e).1
        have hE' := hE e (mem_filter.mp he).1
        have hdpos : (0:ℝ)<d e := by linarith
        have h1 : wpm l e / ((e+1:ℕ):ℝ) ≤ 1/(t:ℝ)^24 := by
          apply (div_le_div_of_nonneg_right (hW e) (by positivity)).trans
          apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hE').trans
          have ht0 : (t:ℝ)≠0 := by positivity
          field_simp; exact le_rfl
        exact (div_le_div_of_nonneg_right h1 hdpos.le).trans (by
          simpa using div_le_div_of_nonneg_left (show 0≤1/(t:ℝ)^24 by positivity) (show (0:ℝ)<1 by norm_num) hdp)
      _ = S.card/(t:ℝ)^24 := by simp [div_eq_mul_inv,nsmul_eq_mul]
      _ ≤ _ := by
        have hh : (S.card:ℝ)≤(t:ℝ)^2*((t:ℝ)^4+1) := by exact_mod_cast hcard
        apply (div_le_div_of_nonneg_right hh (by positivity)).trans
        have hh2 : (1:ℝ)≤(t:ℝ)^4 := one_le_pow₀ (by linarith)
        calc
          _ ≤ ((t:ℝ)^2*(2*(t:ℝ)^4))/(t:ℝ)^24 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by field_simp
  have hB : ∑ e∈B, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤ 1/(t:ℝ)^18 := by
    calc
      _ ≤ ∑ e∈B, wpm l e/(t:ℝ)^18 := by
        apply sum_le_sum
        intro e he
        have hE' := hE e (mem_filter.mp he).1
        have hd : (t:ℝ)^2 ≤ d e := by exact_mod_cast (le_of_not_ge (mem_filter.mp he).2)
        rw [div_div]
        apply div_le_div_of_nonneg_left (wpm_nonneg (by linarith) e) (by positivity)
        calc
          _ = (t:ℝ)^16*(t:ℝ)^2 := by ring
          _ ≤ _ := mul_le_mul hE' hd (by positivity) (by positivity)
      _ = (∑ e∈B, wpm l e)/(t:ℝ)^18 := (sum_div ..).symm
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hsub : B⊆range N := (filter_subset _ _).trans (filter_subset _ _)
        apply (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => wpm_nonneg (by linarith) e)).trans
        simpa [show (2:ℝ)-1=1 by norm_num] using wpm_mgf_partial (show 0≤l by linarith) (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)<2 by norm_num) N
  have hh : ∑ e∈C, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) =
      (∑ e∈S, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ))+(∑ e∈B, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ)) := by
    exact (sum_filter_add_sum_filter_not C (fun e => d e ≤ t^2) _).symm
  change ∑ e∈C, _ ≤ _
  rw [hh]
  exact (add_le_add hS hB).trans_eq (by ring)
#print axioms weighted_center
end ZelinskyAncestor
