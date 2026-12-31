module
public import problems.erdos_sarkozy_divisor_constant.lean.RoughSieve
public import problems.erdos_sarkozy_divisor_constant.lean.ShiftedHarmonic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

theorem rough_nonsquarefree_bound (N y:ℕ) (hy:0<y) :
    ((roughSet N y).filter (fun n=>¬Squarefree n)).card ≤ (N:ℝ)/(y:ℝ) := by
  let B:=(roughSet N y).filter (fun n=>¬Squarefree n)
  let F:=fun p:ℕ=>(Ioc 0 N).filter (fun n=>p*p∣n)
  have hsub : B ⊆ (Ioc y N).biUnion F := by
    intro n hn
    obtain ⟨hnR,hnS⟩:=mem_filter.mp hn
    have H:=mem_filter.mp hnR
    have hn1:1≤n:=(mem_Icc.mp H.1).1
    have hnN:n≤N:=(mem_Icc.mp H.1).2
    rw [Nat.squarefree_iff_prime_squarefree] at hnS
    push Not at hnS
    obtain ⟨p,hp,hd⟩:=hnS
    have hpd:p∣n:=(dvd_mul_right p p).trans hd
    have hpN := (Nat.le_of_dvd (by omega : 0<n) hpd).trans hnN
    have hpy : y<p := by
      by_contra! hpy
      exact H.2 p (Nat.mem_primesLE.mpr ⟨hpy,hp⟩) hpd
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hpy,hpN⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnN⟩,hd⟩⟩
  have hcard : B.card≤∑p∈Ioc y N,(N/(p*p)) := by
    calc
      _≤((Ioc y N).biUnion F).card:=card_le_card hsub
      _≤∑p∈Ioc y N,(F p).card:=card_biUnion_le
      _=_:=sum_congr rfl (fun p hp=>Nat.Ioc_filter_dvd_card_eq_div N (p*p))
  have hreal : (B.card:ℝ)≤∑p∈Ioc y N,(N:ℝ)/(p:ℝ)^2 := by
    calc
      _≤∑p∈Ioc y N,((N/(p*p):ℕ):ℝ):=by exact_mod_cast hcard
      _≤_:=by
        apply sum_le_sum
        intro p hp
        simpa [pow_two,Nat.cast_mul] using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p*p))
  have hsum : ∑p∈Ioc y N,1/(p:ℝ)^2≤1/(y:ℝ) := by
    by_cases h:y≤N
    · have H:=sum_Ioc_inv_sq_le_sub (α:=ℝ) (by omega : y≠0) h
      simpa [one_div] using H.trans (sub_le_self _ (by positivity : 0≤(N:ℝ)⁻¹))
    · have HH:Ioc y N=∅:=by ext p; simp; omega
      rw [HH,sum_empty]
      positivity
  calc
    _≤∑p∈Ioc y N,(N:ℝ)/(p:ℝ)^2:=hreal
    _=(N:ℝ)*∑p∈Ioc y N,1/(p:ℝ)^2:=by rw [mul_sum]; simp [div_eq_mul_inv]
    _≤_:=by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) N)

theorem rough_squarefree_lower (N y:ℕ) (hy:1≤y) {k:ℕ} (hk:Odd k) :
    (N:ℝ)*(roughProduct y-exp (4*primeHarmonic y)/4^(k+1)-1/(y:ℝ))-(y+1:ℝ)^(k+1) ≤ (roughSquarefreeSet N y).card := by
  have H:=rough_count_lower N y hy hk
  have J:=rough_nonsquarefree_bound N y (by omega)
  have HC:((roughSquarefreeSet N y).card:ℝ)+((roughSet N y).filter (fun n=>¬Squarefree n)).card=(roughSet N y).card:=by
    exact_mod_cast card_filter_add_card_filter_not (s:=roughSet N y) Squarefree
  rw [mul_sub,mul_one_div]
  linarith

#print axioms rough_squarefree_lower
end ErdosSarkozySharp
