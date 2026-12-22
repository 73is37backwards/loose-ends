module

public import problems.sullivan_watling_divisibility.lean.MeanTail
public import problems.sullivan_watling_divisibility.lean.MeanCertificate

@[expose] public section

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
noncomputable section
namespace SullivanMean
open Finset

theorem phi_eq_totient (q : ℕ) : phi q=q.totient := by
  unfold phi Nat.totient
  rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [Nat.Coprime,Nat.gcd_comm]

theorem list_range_sum_eq {R : Type*} [AddCommMonoid R] (f : ℕ→R) (n : ℕ) :
    ((List.range n).map f).sum=∑ i∈range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

theorem ceilDiv_upper (n d : ℕ) (hd : 0<d) : n≤d*ceilDiv n d := by
  unfold ceilDiv
  have hh := Nat.mod_add_div (n+d-1) d
  have hlt := Nat.mod_lt (n+d-1) hd
  omega

theorem rounded_ratio (p d : ℕ) (hd : 0<d) :
    (p:ℝ)/(d:ℝ) ≤ (ceilDiv (D*p) d:ℝ)/(D:ℝ) := by
  have hh := ceilDiv_upper (D*p) d hd
  have hD : 0<D := by decide
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hD)).mpr
  exact_mod_cast (show p*D≤ceilDiv (D*p) d*d by simpa [Nat.mul_comm] using hh)

theorem entry_bound (q : ℕ) (hq : 0<q) :
    (q.totient:ℝ)/(q:ℝ)^2*((∑ j∈range 200, term q (j+1))+1/((q:ℝ)^2*200))
      ≤ (entry q:ℝ)/(D:ℝ) := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  simp only [entry,phi_eq_totient]
  rw [list_range_sum_eq,Nat.cast_add,add_div,mul_add,mul_sum,Nat.cast_sum,Finset.sum_div]
  refine add_le_add (sum_le_sum (fun j hj=>?_)) ?_
  · have hd : 0<q*q*(q*(j+1))*(q*(j+1)+1) := by positivity
    have hh := rounded_ratio q.totient _ hd
    apply le_trans _ hh
    unfold term
    push_cast
    have hjr : (0:ℝ)<(j:ℝ)+1 := by positivity
    field_simp
    norm_num
  · have hd : 0<q^4*200 := by positivity
    have hh := rounded_ratio q.totient _ hd
    apply le_trans _ hh
    push_cast
    field_simp
    norm_num

theorem certified_mean_upper_of_exact (hexact : chunk 2 399 + D/(400^2) = 143868736128) :
    Cmean ≤ (143868736128:ℝ)/10^12 := by
  have h := Cmean_upper 400 200 (by decide) (by decide)
  have he : (∑ i∈range (400-1), ((i+2).totient:ℝ)/((i+2:ℕ):ℝ)^2 *
      ((∑ j∈range 200, term (i+2) (j+1))+1/(((i+2:ℕ):ℝ)^2*200))) ≤ (chunk 2 399:ℝ)/D := by
    unfold chunk
    rw [list_range_sum_eq,Nat.cast_sum,Finset.sum_div]
    exact sum_le_sum (fun i hi=>by simpa only [Nat.add_comm] using entry_bound (i+2) (by omega))
  have hh := h.trans (add_le_add he (le_refl (1/(400:ℝ)^2)))
  apply hh.trans_eq
  have ht : 1/(400:ℝ)^2=((D/(400^2):ℕ):ℝ)/D := by norm_num [D]
  rw [ht,←add_div,←Nat.cast_add,hexact]
  norm_num [D]

theorem certified_mean_upper : Cmean≤(143868736128:ℝ)/10^12 :=
  certified_mean_upper_of_exact exact_upper

end SullivanMean
