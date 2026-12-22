module

public import problems.zelinsky_ancestor_density.lean.Poisson
public import problems.zelinsky_ancestor_density.lean.Count

@[expose] public section

open Finset
namespace ZelinskyAncestor
theorem wpm_hr_identity (l : ℝ) (e : ℕ) :
    (1/2:ℝ)^e*(∑ r∈range e, (2*l)^r/(r.factorial:ℝ))=Real.exp l*wpm l e := by
  rw [wpm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  have hh := Nat.le_of_lt (mem_range.mp hr)
  rw [ppm,mul_pow,show ((1/2:ℝ)^e)=((1/2:ℝ)^r)*((1/2:ℝ)^(e-r)) by
    rw [←pow_add,Nat.add_sub_of_le hh]]
  have hp : (1/2:ℝ)^r*2^r=1 := by rw [←mul_pow];norm_num
  have he : Real.exp l*Real.exp (-l)=1 := by rw [←Real.exp_add];simp
  calc
    _ = ((1/2:ℝ)^r*2^r)*((1/2:ℝ)^(e-r))*l^r/(r.factorial:ℝ) := by ring
    _ = _ := by rw [hp,one_mul]; calc
      _ = (Real.exp l*Real.exp (-l))*((1/2:ℝ)^(e-r))*l^r/(r.factorial:ℝ) := by rw [he,one_mul]
      _ = _ := by ring

/-- Uniform finite reciprocal square sum. -/
theorem sum_inv_sq_le_two (N : ℕ) : ∑ j∈Icc 1 N, 1/(j:ℝ)^2≤2 := by
  by_cases h : 0 < N
  · have hh : Icc 1 N=insert 1 (Ioc 1 N) := by ext j; simp; omega
    rw [hh,sum_insert (by simp)]
    norm_num
    have H : ∑ j∈Ioc 1 N, 1/(j:ℝ)^2≤1 := by
      calc
        _ ≤ ∑ j∈Ioc 1 N, 1/((j:ℝ)*(j-1)) := by
          apply sum_le_sum
          intro j hj
          have hj2 : (2:ℝ)≤j := by exact_mod_cast (show 2≤j by have := (mem_Ioc.mp hj).1; omega)
          apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
        _ = _ - 1/(N:ℝ) := by simpa using reciprocal_telescoping 1 N (by decide) (by omega)
        _ ≤ _ := sub_le_self _ (by positivity)
    simp only [one_div] at H
    linarith
  · have hN : N=0 := by omega
    subst N
    simp

/-- A sum over multiples of D is bounded by 2/D². -/
theorem sum_inv_sq_multiples (N D : ℕ) (hD : 0 < D) :
    ∑ v∈(Icc 1 N).filter (fun v=>D∣v), 1/(v:ℝ)^2≤2/(D:ℝ)^2 := by
  let F := (Icc 1 N).filter (fun v=>D∣v)
  let f (v : ℕ) := v/D
  have hf : Set.InjOn f F := by
    intro x hx y hy he
    have hxd := Nat.div_mul_cancel (mem_filter.mp hx).2
    have hyd := Nat.div_mul_cancel (mem_filter.mp hy).2
    dsimp [f] at he
    rw [←hxd,←hyd,he]
  have hsub : F.image f⊆Icc 1 N := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    have hvd := Nat.div_mul_cancel (mem_filter.mp hv).2
    have hvI := mem_Icc.mp (mem_filter.mp hv).1
    have hpos : 0 < v/D := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h,zero_mul] at hvd
      omega
    exact mem_Icc.mpr ⟨hpos,(Nat.div_le_self _ _).trans hvI.2⟩
  have hh : ∑ v∈F, 1/(v:ℝ)^2 =
      ∑ v∈F, (1/(f v:ℝ)^2)/(D:ℝ)^2 := by
    apply sum_congr rfl
    intro v hv
    have h := Nat.div_mul_cancel (mem_filter.mp hv).2
    have h' : (f v:ℝ)*(D:ℝ)=v := by exact_mod_cast h
    rw [div_div,←mul_pow, h']
  rw [hh,←sum_div]
  have heq : ∑ v∈F, 1/(f v:ℝ)^2 = ∑ j∈F.image f, 1/(j:ℝ)^2 := (sum_image (g:=f) (f:=fun j:ℕ=>1/(j:ℝ)^2) hf).symm
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)).trans (sum_inv_sq_le_two N)
#print axioms sum_inv_sq_multiples
end ZelinskyAncestor
