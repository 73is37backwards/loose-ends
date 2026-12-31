module
public import problems.erdos_0983.lean.growth.StretchNumeric
public import problems.erdos_0983.lean.growth.Stretch4Allocate
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

/-- The lower exponent from stretched four-uniform sparse hypergraphs,
including the constant one-half plateau when the excess exponent is at
most one-third. -/
theorem stretch_four_lower {t:ℕ→ℕ} {a β:ℝ}
    (ha:a≤7/15) (hβ:β<(5-9*max a (1/3))/4)
    (ht0:∀ᶠ n in atTop,0<t n)
    (ht:Tendsto (fun n=>log (t n:ℝ)/X n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,β<log (f (n.primeCounting+t n) n:ℝ)/X n := by
  filter_upwards [stretch_four_numeric_exists ha hβ ht0 ht,X_tendsto.eventually_gt_atTop 0] with n he hx
  obtain ⟨c,b,z,r,len,htn,hlen,hr,hN,hT,hMsize,hHsize,hcb,hbz,hc2,hz2,hzn,hbud,hlog⟩ := he
  let P := c.primesLE
  let M := b.primesLE\P
  let H := z.primesLE\b.primesLE
  have hPsub : P⊆b.primesLE := fun p hp=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hcb,(Nat.mem_primesLE.mp hp).2⟩
  have hBsub : b.primesLE⊆z.primesLE := fun p hp=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hbz,(Nat.mem_primesLE.mp hp).2⟩
  have hZsub : z.primesLE⊆n.primesLE := fun p hp=>Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hzn,(Nat.mem_primesLE.mp hp).2⟩
  have hPc : ∀ a∈P,a≤c := fun a ha=>(Nat.mem_primesLE.mp ha).1
  have hMc : ∀ a∈M,a≤b := fun a ha=>(Nat.mem_primesLE.mp (mem_sdiff.mp ha).1).1
  have hHc : ∀ a∈H,a≤z := fun a ha=>(Nat.mem_primesLE.mp (mem_sdiff.mp ha).1).1
  have hPM : Disjoint P M := disjoint_left.mpr (fun x hx hm=>(mem_sdiff.mp hm).2 hx)
  have hPH : Disjoint P H := disjoint_left.mpr (fun x hx hh=>(mem_sdiff.mp hh).2 (hPsub hx))
  have hMH : Disjoint M H := disjoint_left.mpr (fun x hx hh=>(mem_sdiff.mp hh).2 (mem_sdiff.mp hx).1)
  have hf := stretch4_lower (r:=r) (L:=len) htn hlen P M H (hPsub.trans (hBsub.trans hZsub))
    (sdiff_subset.trans (hBsub.trans hZsub)) (sdiff_subset.trans hZsub) hPM hPH hMH
    hPc hMc hHc (hcb.trans hbz) hbz (by simpa [pow_two] using hc2) (by simpa [pow_two] using hz2)
    hN hT (by simpa only [Nat.mul_comm,P,M] using hMsize)
    ((Nat.mul_le_mul_left _ (Nat.sub_le len 2)).trans hHsize) (by simpa only [P,Nat.reduceSub] using hbud)
  have hpos : 0<len*r := Nat.mul_pos (by omega) hr
  have hfr : ((len*r:ℕ):ℝ)<f (n.primeCounting+t n) n := by exact_mod_cast hf
  exact hlog.trans (div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hpos) hfr) hx)

#print axioms stretch_four_lower
end Erdos983Intermediate.Growth
