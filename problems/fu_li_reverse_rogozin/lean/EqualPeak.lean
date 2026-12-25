module

public import problems.fu_li_reverse_rogozin.lean.HeterogeneousMain
public import problems.fu_li_reverse_rogozin.lean.GeneralIid

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

lemma expScaleLaw_replicate (a:ℝ) (m:ℕ) :
    expScaleLaw (List.replicate (m+1) a)=convCopies (signedGammaLaw 0 a) m :=by
  let _ := signedGammaLaw_probability 0 a
  induction m with
  | zero => simp [List.replicate,convCopies,conv_dirac_zero]
  | succ m ih =>
    let _ := signedGammaLaw_probability m a
    rw [List.replicate_succ,expScaleLaw_cons,ih,convCopies]
    rw [convCopies_exp,conv_comm]

/-- Sharp gamma peak bound for arbitrary independent scalar log-concave
inputs having the same peak, without assuming identical distributions. -/
theorem reverse_rogozin_equal_peak (L:List GeneralDensity) (m:ℕ)
    (hlen:L.length=m+1) {M C:ℝ} (hM:0<M) (hpeak:∀d∈L,d.M=M)
    (hC:0≤C) (hdom:generalSumLaw L≤ENNReal.ofReal C • volume) : M*gammaPeak m≤C :=by
  have hne:L≠[]:=by intro H; simp [H] at hlen
  have E:=reverse_rogozin_heterogeneous L hne hC hdom
  rw [generalExpLaw_eq] at E
  have hmap:L.map (fun d=>1/d.M)=List.replicate (m+1) (1/M):=by
    have H := (List.eq_replicate_length (a:=1/M) (l:=L.map (fun d=>1/d.M))).mpr (by
      intro b hb
      obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hb
      rw [hpeak d hd])
    simpa [hlen] using H
  rw [hmap,expScaleLaw_replicate] at E
  have ha:0<1/M:=one_div_pos.mpr hM
  by_cases hm:m=0
  · subst m
    rw [convCopies,←positiveExpMode_law (1/M) ha] at E
    have H: (positiveExpMode (1/M) ha).M≤C := (positiveExpMode (1/M) ha).domination hC E _
    rw [positiveExpMode_peak,one_div_one_div] at H
    simpa [gammaPeak_formula] using H
  · have eq:alLaw (1/M) 0=signedGammaLaw 0 (1/M):=by
      let _ := signedGammaLaw_probability 0 (1/M)
      rw [alLaw,neg_zero,signedGamma_zero,conv_dirac_zero]
    rw [←eq] at E
    have H:=split_peak_domination (Nat.pos_of_ne_zero hm) ha.le (by norm_num : (0:ℝ)≤0)
        (by simpa using ha) hC E
    rwa [add_zero,div_div_eq_mul_div,div_one,mul_comm] at H

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.reverse_rogozin_equal_peak
