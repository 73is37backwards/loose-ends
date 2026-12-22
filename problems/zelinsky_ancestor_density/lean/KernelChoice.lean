module

public import problems.zelinsky_ancestor_density.lean.Kernel

@[expose] public section

namespace ZelinskyAncestor
noncomputable def sd (e:ℕ) : ℕ×ℕ := by
  classical
  exact ⟨Classical.choose (exists_sq_mul_squarefree (e+1)),Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree (e+1)))⟩
noncomputable def de (e:ℕ) := (sd e).2
noncomputable def se (e:ℕ) := (sd e).1
noncomputable def De (e:ℕ) := de e*se e
theorem ds_spec (e:ℕ) : e+1=de e*(se e)^2 ∧ Squarefree (de e) := by
  have hh : (se e)^2*de e=e+1 ∧ Squarefree (de e) := Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree (e+1)))
  exact ⟨hh.1.symm.trans (mul_comm _ _),hh.2⟩
theorem ds_pos (e:ℕ) : 0 < de e ∧ 0 < se e := by
  have h := (ds_spec e).1
  constructor
  · by_contra hn
    rw [Nat.eq_zero_of_not_pos hn,zero_mul] at h
    omega
  · by_contra hn
    rw [Nat.eq_zero_of_not_pos hn,zero_pow (by decide),mul_zero] at h
    omega
theorem De_pos (e:ℕ) : 0 < De e := Nat.mul_pos (ds_pos e).1 (ds_pos e).2
theorem De_sq (e:ℕ) : (De e)^2=(e+1)*de e := by
  unfold De
  conv_rhs => rw [(ds_spec e).1]
  ring
theorem De_dvd {e v:ℕ} (hv:0 < v) (h:e+1∣v^2) : De e∣v := by
  rw [(ds_spec e).1] at h
  exact (squarefree_square_divisor (ne_of_gt (ds_pos e).1) (ne_of_gt (ds_pos e).2) (ne_of_gt hv) (ds_spec e).2).mp h
end ZelinskyAncestor
