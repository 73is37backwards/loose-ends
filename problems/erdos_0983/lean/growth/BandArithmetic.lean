module
public import problems.erdos_0983.lean.growth.BandFinite
public import problems.erdos_0983.lean.phase.PrimeAttachment
@[expose] public section

namespace Erdos983Intermediate.Critical
open Finset Filter Real
open scoped BigOperators Topology

def dyadicBand (b : ℕ) : Finset ℕ := (2^(b+1):ℕ).primesLE \ (2^b:ℕ).primesLE

theorem dyadicBand_mem {b p:ℕ} : p∈dyadicBand b ↔ Nat.Prime p ∧ 2^b<p ∧ p≤2^(b+1) := by
  unfold dyadicBand
  simp only [Finset.mem_sdiff,Nat.mem_primesLE]
  by_cases hp : Nat.Prime p
  · simp_all; omega
  · simp_all

theorem dyadicBand_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (dyadicBand i) (dyadicBand j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_,hpi,hpi'⟩ := dyadicBand_mem.mp hp
  obtain ⟨_,hpj,hpj'⟩ := dyadicBand_mem.mp hq
  by_cases hij : i<j
  · have H : (2:ℕ)^(i+1)≤2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have H : (2:ℕ)^(j+1)≤2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem dyadicBand_eventual : ∀ᶠ b : ℕ in atTop,
    (2:ℝ)^b/(10*((b:ℝ)+1)) ≤ ((dyadicBand b).card:ℝ) := by
  have ht : Tendsto (fun b:ℕ => (2:ℝ)^(b+1)) atTop atTop := by
    have H := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
    exact H.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually Param.real_half_band_lower] with b hb
  have heq : Param.lowerBand ((2:ℝ)^(b+1))=dyadicBand b := by
    unfold Param.lowerBand dyadicBand
    rw [show (2:ℝ)^(b+1)=(↑((2:ℕ)^(b+1)):ℝ) by push_cast; rfl,
      Nat.floor_natCast]
    rw [show (↑((2:ℕ)^(b+1)):ℝ)/2=(↑((2:ℕ)^b):ℝ) by push_cast; rw [pow_succ]; ring,
      Nat.floor_natCast]
  have hc := (Param.lowerBand_properties (by positivity : 0≤(2:ℝ)^(b+1))).2
  rw [← hc,heq] at hb
  rw [Real.log_pow] at hb
  have hl : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have hl' : log (2:ℝ)≤1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  apply le_trans _ hb
  rw [pow_succ,Nat.cast_succ]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H := mul_le_mul_of_nonneg_left hl' (show 0≤(2:ℝ)^b*((b:ℝ)+1) by positivity)
  nlinarith only [H, pow_nonneg (show (0:ℝ)≤2 by norm_num) b,show 0≤(b:ℝ) by positivity]

noncomputable def broadPool (B w : ℕ) : Finset ℕ := (2^(B+w+1):ℕ).primesLE

/-- Pigeonhole log-band construction, with completely explicit numerical
conditions and constants. -/
theorem broad_family_bound (n d B w : ℕ) (hd : 0<d) (hw : w+2≤B)
    (hn : (2:ℕ)^(d*B)≤n)
    (hpnt : ∀ j, B-w-2≤j → j≤B+w → (2:ℝ)^j/(10*((B+w+1:ℕ):ℝ))≤(dyadicBand j).card)
    (hlg : (d:ℝ)≤(2:ℝ)^(B-w-2)/(20*((B+w+1:ℕ):ℝ))) :
    (2:ℝ)^(d*B)*(((w+1:ℕ):ℝ)/(80*((B+w+1:ℕ):ℝ)))^d / ((d*w+1:ℕ):ℝ) ≤
      (d.factorial:ℝ)*(primeProductFamily (broadPool B w) d n).card := by
  classical
  obtain ⟨σ,hσ,hpat⟩ := band_pattern_pigeonhole d w
  let b := B-(σ/d+2)
  have hσd : σ/d≤w := by exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hσ)
  have hb : b+(σ/d+2)=B := Nat.sub_add_cancel (by omega)
  have hmod := Nat.mod_add_div σ d
  have hmodlt := Nat.mod_lt σ hd
  have hbSum : d*b+d*(σ/d)+2*d=d*B := by
    have H := congrArg (fun z => d*z) hb
    simp only [Nat.mul_add] at H
    omega
  have hsumUpper : d*b+σ+d ≤ d*B := by omega
  have hsumLower : d*B≤d*b+σ+2*d := by omega
  have hjLow : ∀ j:ℕ, B-w-2≤b+j := by intro j; omega
  have hjHigh : ∀ j≤w, b+j≤B+w := by intro j hj; exact Nat.add_le_add (Nat.sub_le ..) hj
  let K := (2:ℝ)^b/(20*((B+w+1:ℕ):ℝ))
  have hK : 0≤K := by positivity
  have hsize : ∀ j≤w, K*(2:ℝ)^j≤((dyadicBand (b+j)).card-d:ℕ) := by
    intro j hj
    have hp := hpnt (b+j) (hjLow j) (hjHigh j hj)
    have hpow : (2:ℝ)^(B-w-2)≤(2:ℝ)^(b+j) := pow_le_pow_right₀ (by norm_num) (hjLow j)
    have hd' := hlg.trans (div_le_div_of_nonneg_right hpow (by positivity : 0≤20*((B+w+1:ℕ):ℝ)))
    have hcard : (d:ℝ)≤(dyadicBand (b+j)).card := by
      have H : (2:ℝ)^(b+j)/(20*((B+w+1:ℕ):ℝ))≤(2:ℝ)^(b+j)/(10*((B+w+1:ℕ):ℝ)) := by gcongr; norm_num
      exact (hd'.trans H).trans hp
    rw [Nat.cast_sub (by exact_mod_cast hcard)]
    dsimp [K]
    rw [pow_add] at hp hd'
    have hEq : (2:ℝ)^b/(20*((B+w+1:ℕ):ℝ))*2^j=(2:ℝ)^b*2^j/(20*((B+w+1:ℕ):ℝ)) := by ring
    rw [hEq]
    have hEq' : (2:ℝ)^b*2^j/(10*((B+w+1:ℕ):ℝ))=2*((2:ℝ)^b*2^j/(20*((B+w+1:ℕ):ℝ))) := by ring
    linarith only [hp,hd',hEq']
  have hsubset : ∀ j≤w, dyadicBand (b+j)⊆broadPool B w := by
    intro j hj p hp
    obtain ⟨hpp,_,hpu⟩ := dyadicBand_mem.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpu.trans (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (hjHigh j hj))),hpp⟩
  have hdisj : ∀ i≤w, ∀ j≤w, i≠j→Disjoint (dyadicBand (b+i)) (dyadicBand (b+j)) := by
    intro i hi j hj h
    apply dyadicBand_disjoint
    omega
  have hprod : ∀ s ∈ bandPatterns d w σ, ∀ v ∈ injTuples (fun i => dyadicBand (b+s i)), ∏ i, v i ≤ n := by
    intro s hs v hv
    have hσ' := (mem_bandPatterns.mp hs).2
    have hv' := (mem_injTuples.mp hv).1
    calc
      _ ≤ ∏ i : Fin d, (2:ℕ)^(b+s i+1) := Finset.prod_le_prod (fun i _ => (dyadicBand_mem.mp (hv' i)).2.2)
      _ = (2:ℕ)^(d*b+σ+d) := by
        rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,hσ']
        simp
      _ ≤ (2:ℕ)^(d*B) := Nat.pow_le_pow_right (by norm_num) hsumUpper
      _ ≤ n := hn
  have H := band_family_weight_lower (broadPool B w) d n w σ (fun j => dyadicBand (b+j)) hsubset hdisj hprod K hK hsize
  have hpR : ((w+1:ℕ):ℝ)^d ≤ ((d*w+1:ℕ):ℝ)*(bandPatterns d w σ).card := by exact_mod_cast hpat
  have hA : 0<((d*w+1:ℕ):ℝ) := by positivity
  have Hpat : ((w+1:ℕ):ℝ)^d / ((d*w+1:ℕ):ℝ) ≤ (bandPatterns d w σ).card := (div_le_iff₀ hA).mpr (by rw [mul_comm]; exact hpR)
  have Hbase : (2:ℝ)^(d*B) ≤ (2:ℝ)^(d*b+σ+2*d) := pow_le_pow_right₀ (by norm_num) hsumLower
  have Hbase' : (2:ℝ)^(d*B)/(4:ℝ)^d ≤ (2:ℝ)^(d*b+σ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2:ℝ)^(d*b+σ+2*d) := Hbase
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have heq : (2:ℝ)^(d*B)*(((w+1:ℕ):ℝ)/(80*((B+w+1:ℕ):ℝ)))^d / ((d*w+1:ℕ):ℝ) =
      (((w+1:ℕ):ℝ)^d/((d*w+1:ℕ):ℝ))*((2:ℝ)^(d*B)/4^d)/(20*((B+w+1:ℕ):ℝ))^d := by
    rw [div_pow]
    have H : (80*((B+w+1:ℕ):ℝ))^d=(4:ℝ)^d*(20*((B+w+1:ℕ):ℝ))^d := by rw [←mul_pow]; ring_nf
    rw [H]
    ring
  rw [heq]
  calc
    _ ≤ ((bandPatterns d w σ).card:ℝ)*((2:ℝ)^(d*b+σ))/(20*((B+w+1:ℕ):ℝ))^d := by
      gcongr
    _ = ((bandPatterns d w σ).card:ℝ)*K^d*(2:ℝ)^σ := by
      dsimp [K]
      rw [div_pow, ← pow_mul, pow_add]
      rw [Nat.mul_comm b d]
      ring
    _ ≤ _ := H

theorem broad_family_eventual (d B w : ℕ → ℕ)
    (hd : ∀ᶠ n in atTop, 0<d n) (hw : ∀ᶠ n in atTop, w n+2≤B n)
    (hn : ∀ᶠ n in atTop, (2:ℕ)^(d n*B n)≤n)
    (hgrow : Tendsto (fun n => B n-w n-2) atTop atTop)
    (hlg : ∀ᶠ n in atTop, (d n:ℝ)≤(2:ℝ)^(B n-w n-2)/(20*((B n+w n+1:ℕ):ℝ))) :
    ∀ᶠ n in atTop, (2:ℝ)^(d n*B n)*(((w n+1:ℕ):ℝ)/(80*((B n+w n+1:ℕ):ℝ)))^(d n) / ((d n*w n+1:ℕ):ℝ) ≤
      ((d n).factorial:ℝ)*(primeProductFamily (broadPool (B n) (w n)) (d n) n).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp dyadicBand_eventual
  filter_upwards [hd,hw,hn,hgrow.eventually (eventually_ge_atTop N),hlg] with n hd hw hn hg hl
  apply broad_family_bound n (d n) (B n) (w n) hd hw hn _ hl
  intro j hj hj'
  apply le_trans _ (hN j (hg.trans hj))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact_mod_cast Nat.succ_le_succ hj'

theorem broadPool_subset {B w n : ℕ} (h : (2:ℕ)^(B+w+1)≤n) : broadPool B w ⊆ n.primesLE := by
  intro p hp
  have hh := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hh.1.trans h,hh.2⟩

#print axioms dyadicBand_eventual
#print axioms broad_family_bound
#print axioms broad_family_eventual
#print axioms broadPool_subset

end Erdos983Intermediate.Critical
