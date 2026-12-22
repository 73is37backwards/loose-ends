module
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperStop
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerPotential
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section

variable {Ω ι:Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]

def fibre (F:Ω→ι) (a:ι) : Finset Ω := univ.filter (fun ω=>F ω=a)
def representative (F:Ω→ι) (a:ι) : Ω := Function.invFun F a

omit [DecidableEq Ω] in
theorem representative_spec (F:Ω→ι) {a:ι} (ha:a∈univ.image F) :
    F (representative F a)=a := by
  obtain ⟨x,_,hx⟩:=mem_image.mp ha
  exact Function.invFun_eq ⟨x,hx⟩

def aliveEvent (B:ℝ) (Y:Ω→ℕ→ℝ) (j:ℕ) : Finset Ω :=
  univ.filter (fun ω=>alive B Y ω j)

omit [Nonempty Ω] in
theorem aliveInd_ind (B:ℝ) (Y:Ω→ℕ→ℝ) (j:ℕ) (ω:Ω) :
    aliveInd B Y ω j=ind (aliveEvent B Y j) ω := by simp [aliveInd,ind,aliveEvent]

/-- A finite partition by prefix values; each predictable weight is constant
on its fibre. -/
theorem expect_fibre_partition (F:Ω→ι) (w:Ω→ℝ)
    (hw:∀x y,F x=F y→w x=w y) (E:Finset Ω) :
    expect (fun ω=>w ω*ind E ω)=
      ∑a∈univ.image F,w (representative F a)*eventProb (fibre F a∩E) := by
  classical
  have he : E=(univ.image F).biUnion (fun a=>fibre F a∩E) := by
    ext ω
    simp only [mem_biUnion,mem_image,mem_univ,true_and,mem_inter,fibre,mem_filter]
    constructor
    · intro h
      exact ⟨F ω,⟨ω,rfl⟩,rfl,h⟩
    · rintro ⟨_,_,_,h⟩
      exact h
  have hdis : ∀ a∈univ.image F,∀ b∈univ.image F,a≠b→Disjoint (fibre F a∩E) (fibre F b∩E) := by
    intro a _ b _ hab
    rw [disjoint_left]
    intro ω hω hω'
    exact hab (((mem_filter.mp (mem_inter.mp hω).1).2).symm.trans (mem_filter.mp (mem_inter.mp hω').1).2)
  unfold ErdosHall.expect ind eventProb
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  conv_lhs=>rw [he,sum_biUnion hdis]
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  have hrep := representative_spec F ha
  rw [←mul_div_assoc]
  congr 1
  calc
    _ = ∑ω∈fibre F a∩E,w (representative F a) := by
      apply sum_congr rfl
      intro ω hω
      exact hw ω _ (((mem_filter.mp (mem_inter.mp hω).1).2).trans hrep.symm)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- At each prefix, the future-alive count has a geometric envelope,
including the step zero. This lemma explicitly avoids any optional stopping
or regular conditional distribution. -/
theorem fibre_alive_sum (F:Ω→ι) (Y:Ω→ℕ→ℝ) (B:ℝ) (j M:ℕ) (a:ι)
    (ha:a∈univ.image F) (D:ℝ→ℕ) (r K:ℝ) (hr:0≤r) (hr1:r<1)
    (_hK:0≤K)
    (hY:∀x y,F x=F y→Y x j=Y y j)
    (hAlive:∀x y,F x=F y→(alive B Y x j↔alive B Y y j))
    (hind:∀ n≤M,∀R:ℝ,eventProb (fibre F a∩incrementEvent (fun (t:ℕ) (ω:Ω)=>Y ω t) R j n)=
      eventProb (fibre F a)*eventProb (incrementEvent (fun (t:ℕ) (ω:Ω)=>Y ω t) R j n))
    (htail:∀R:ℝ,0≤R→∀n≤M,D R≤n→
      eventProb (incrementEvent (fun (t:ℕ) (ω:Ω)=>Y ω t) R j n)≤r^n)
    (hD:∀R:ℝ,0≤R→(D R:ℝ)+1/(1-r)≤K*(R+1)) :
    (∑n∈range (M+1),eventProb (fibre F a∩aliveEvent B Y (j+n)))≤
      eventProb (fibre F a)*K*(aliveInd B Y (representative F a) j*(B-Y (representative F a) j+1)) := by
  let ω₀:=representative F a
  have hrep:F ω₀=a:=representative_spec F ha
  by_cases h:alive B Y ω₀ j
  · let R:=B-Y ω₀ j
    have hR:0≤R:=sub_nonneg.mpr (h j le_rfl).le
    have hb (n:ℕ) (hn:n≤M): eventProb (fibre F a∩aliveEvent B Y (j+n))≤
      eventProb (fibre F a)*visitEnvelope (D R) r n := by
      unfold visitEnvelope
      split_ifs with hsmall
      · rw [mul_one]
        exact eventProb_mono inter_subset_left
      · have hs:fibre F a∩aliveEvent B Y (j+n)⊆
            fibre F a∩incrementEvent (fun (t:ℕ) (ω:Ω)=>Y ω t) R j n := by
          intro ω hw
          obtain ⟨hω,hA⟩:=mem_inter.mp hw
          have he : F ω=F ω₀ := (mem_filter.mp hω).2.trans hrep.symm
          have hy:=hY ω ω₀ he
          have hA':alive B Y ω (j+n):=(mem_filter.mp hA).2
          exact mem_inter.mpr ⟨hω,mem_filter.mpr ⟨mem_univ _,by dsimp [R];linarith [hA' (j+n) le_rfl]⟩⟩
        apply (eventProb_mono hs).trans
        rw [hind n hn R]
        exact mul_le_mul_of_nonneg_left (htail R hR n hn (by omega)) (eventProb_nonneg _)
    calc
      _ ≤ ∑n∈range (M+1),eventProb (fibre F a)*visitEnvelope (D R) r n :=
        sum_le_sum (fun n hn=>hb n (by have:=mem_range.mp hn;omega))
      _ = eventProb (fibre F a)*(∑n∈range (M+1),visitEnvelope (D R) r n) := by rw [mul_sum]
      _ ≤ eventProb (fibre F a)*((D R:ℝ)+1/(1-r)) := mul_le_mul_of_nonneg_left
        (visitEnvelope_sum (D R) M hr hr1) (eventProb_nonneg _)
      _ ≤ eventProb (fibre F a)*(K*(R+1)) := mul_le_mul_of_nonneg_left (hD R hR) (eventProb_nonneg _)
      _ = _ := by simp [aliveInd,h,R,ω₀,mul_assoc]
  · have hh (n:ℕ): fibre F a∩aliveEvent B Y (j+n)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hw
      obtain ⟨hω,hA⟩:=mem_inter.mp hw
      have he:F ω=F ω₀:=(mem_filter.mp hω).2.trans hrep.symm
      exact h ((hAlive ω ω₀ he).mp (alive_mono (by omega:j≤j+n) (mem_filter.mp hA).2))
    simp [hh,eventProb,aliveInd,h,ω₀]

theorem remaining_weighted_alive (F:Ω→ι) (Y:Ω→ℕ→ℝ) (B:ℝ) (j M:ℕ)
    (w:Ω→ℝ) (hw0:∀ω,0≤w ω) (hw:∀x y,F x=F y→w x=w y)
    (hY:∀x y,F x=F y→Y x j=Y y j)
    (hAlive:∀x y,F x=F y→(alive B Y x j↔alive B Y y j))
    (K:ℝ)
    (hFibre:∀ a∈univ.image F,
      (∑n∈range (M+1),eventProb (fibre F a∩aliveEvent B Y (j+n)))≤
        eventProb (fibre F a)*K*(aliveInd B Y (representative F a) j*(B-Y (representative F a) j+1))) :
    (∑n∈range (M+1),expect (fun ω=>w ω*aliveInd B Y ω (j+n)))≤
      K*expect (fun ω=>w ω*aliveInd B Y ω j*(B-Y ω j+1)) := by
  have hf:∀x y,F x=F y→w x*aliveInd B Y x j*(B-Y x j+1)=w y*aliveInd B Y y j*(B-Y y j+1) := by
    intro x y he
    rw [hw x y he,hY x y he,aliveInd,aliveInd,propext (hAlive x y he)]
  have he:∀n,expect (fun ω=>w ω*aliveInd B Y ω (j+n))=
      ∑a∈univ.image F,w (representative F a)*eventProb (fibre F a∩aliveEvent B Y (j+n)) := by
    intro n
    simp_rw [aliveInd_ind]
    exact expect_fibre_partition F w hw _
  simp_rw [he]
  rw [sum_comm]
  have hrhs:expect (fun ω=>w ω*aliveInd B Y ω j*(B-Y ω j+1))=
      ∑a∈univ.image F,(w (representative F a)*aliveInd B Y (representative F a) j*
        (B-Y (representative F a) j+1))*eventProb (fibre F a) := by
    have H:=expect_fibre_partition F (fun ω=>w ω*aliveInd B Y ω j*(B-Y ω j+1)) hf univ
    simpa [ind] using H
  rw [hrhs,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [←mul_sum]
  have H:=mul_le_mul_of_nonneg_left (hFibre a ha) (hw0 (representative F a))
  convert H using 1; ring

#print axioms expect_fibre_partition
#print axioms fibre_alive_sum
#print axioms remaining_weighted_alive
end
end Occupancy

