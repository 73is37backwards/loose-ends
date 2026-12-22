module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrefixModel
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

open Finset Filter
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

theorem occupancy_prime_pow_antitone (n p : ℕ) (hn:0<n) (hp:p.Prime) (hc:n.Coprime p) :
    Antitone (fun k:ℕ=>occupancy (n*p^k)) :=
  antitone_nat_of_succ_le (fun k=>occupancy_prime_pow_decreasing n p k hn hp hc)

theorem product_occupancy_anti (P:Finset ℕ) (hP:∀ p∈P,p.Prime)
    (a b:ℕ→ℕ) (hab:∀ p∈P,a p≤b p)
    (n:ℕ) (hn:0<n) (hc:∀ p∈P,n.Coprime p) :
    occupancy (n*∏ p∈P,p^(b p)) ≤ occupancy (n*∏ p∈P,p^(a p)) := by
  induction P using Finset.induction_on generalizing n with
  | empty => simp
  | insert p P hp ih =>
    have hprime := hP p (mem_insert_self _ _)
    have hP' : ∀ q∈P,q.Prime := fun q hq=>hP q (mem_insert_of_mem hq)
    have hab' : ∀ q∈P,a q≤b q := fun q hq=>hab q (mem_insert_of_mem hq)
    have hcp : n.Coprime p := hc p (mem_insert_self _ _)
    have hcop : ∀ q∈P,(n*p^(b p)).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hc q (mem_insert_of_mem hq),Nat.coprime_pow_primes _ 1 hprime (hP' q hq) (fun h=>hp (h ▸ hq)) |>.of_dvd_right (by simp)⟩
    have H := ih hP' hab' (n*p^(b p)) (mul_pos hn (pow_pos hprime.pos _)) hcop
    rw [Finset.prod_insert hp,Finset.prod_insert hp]
    calc
      _ = occupancy (n*p^(b p)*(∏ q∈P,q^b q)) := by rw [mul_assoc]
      _ ≤ occupancy (n*p^(b p)*(∏ q∈P,q^a q)) := H
      _ = occupancy ((n*(∏ q∈P,q^a q))*p^(b p)) := by rw [mul_right_comm n]
      _ ≤ occupancy ((n*(∏ q∈P,q^a q))*p^(a p)) := by
        apply occupancy_prime_pow_antitone _ p (mul_pos hn (Finset.prod_pos (fun q hq=>pow_pos (hP' q hq).pos _))) hprime
        · apply Nat.coprime_mul_iff_left.mpr
          refine ⟨hcp,Nat.Coprime.prod_left (fun q hq=>?_ )⟩
          simpa using Nat.coprime_pow_primes (a q) 1 (hP' q hq) hprime (fun he=>hp (he ▸ hq))
        · exact hab p (mem_insert_self _ _)
      _ = _ := by rw [mul_right_comm n,mul_assoc]

theorem cutoffOccupancy_exp_anti (e:ℕ≃Nat.Primes) (v w:ℕ→ℕ)
    (h:∀ i,v i≤w i) (y:ℕ) :
    cutoffOccupancy e y w≤cutoffOccupancy e y v := by
  unfold cutoffOccupancy cutoffModel
  have H := product_occupancy_anti y.primesLE (fun _ hp=>Nat.prime_of_mem_primesLE hp)
    (exponentAt e v) (exponentAt e w) (fun p hp=>?_) 1 (by decide) (fun _ _=>Nat.coprime_one_left _)
  · simpa only [one_mul] using H
  · have H := Nat.prime_of_mem_primesLE hp
    simp only [exponentAt,dite_eq_left H]
    exact h _

theorem limitOccupancy_exp_anti (e:ℕ≃Nat.Primes) (v w:ℕ→ℕ)
    (h:∀ i,v i≤w i) :
    limitOccupancy e w ≤ limitOccupancy e v :=
  le_of_tendsto_of_tendsto (cutoffOccupancy_tendsto e w) (cutoffOccupancy_tendsto e v)
    (Eventually.of_forall (cutoffOccupancy_exp_anti e v w h))

#print axioms limitOccupancy_exp_anti
end
end Occupancy
