module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic
@[expose] public section
namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

def pairCost (m:ℕ) (g:ℕ→ℝ) (k:ℕ) : ℝ :=
  ∑ j∈range m,g (k+2*j+1)

private theorem pairCost_step (m:ℕ) (g:ℕ→ℝ)
    (hp:∀ k,g (k+(2*m+1))=g k) (k:ℕ) :
    pairCost m g (k+2)-pairCost m g k=g k-g (k+1) := by
  have H : (∑j∈range (m+1),g (k+2*j+1))=
      pairCost m g (k+2)+g (k+1) := by
    rw [sum_range_succ']
    unfold pairCost
    congr 1
    · apply sum_congr rfl
      intro j _
      congr 1
      omega
  have H' : (∑j∈range (m+1),g (k+2*j+1))=
      pairCost m g k+g k := by
    rw [sum_range_succ,pairCost]
    congr 1
    rw [show k+2*m+1=k+(2*m+1) by omega,hp]
  linarith

theorem pairCost_shift (m:ℕ) (g:ℕ→ℝ)
    (hp:∀ k,g (k+(2*m+1))=g k) (k j:ℕ) :
    pairCost m g (k+2*j)-pairCost m g k =
      ∑ t∈range j,(g (k+2*t)-g (k+2*t+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,show k+2*(j+1)=k+2*j+2 by omega,←ih]
    linarith [pairCost_step m g hp (k+2*j)]

theorem pairCost_period (m:ℕ) (g:ℕ→ℝ)
    (hp:∀ k,g (k+(2*m+1))=g k) (k:ℕ) :
    pairCost m g (k+(2*m+1))=pairCost m g k := by
  unfold pairCost
  apply sum_congr rfl
  intro j _
  rw [show k+(2*m+1)+2*j+1=k+2*j+1+(2*m+1) by omega,hp]

private theorem pairCost_mod (m:ℕ) (g:ℕ→ℝ)
    (hp:∀ k,g (k+(2*m+1))=g k) (k:ℕ) :
    pairCost m g k=pairCost m g (k%(2*m+1)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk:k<2*m+1
    · rw [Nat.mod_eq_of_lt hk]
    · have hlt : k-(2*m+1)<k := by omega
      have H:=pairCost_period m g hp (k-(2*m+1))
      rw [show k-(2*m+1)+(2*m+1)=k by omega] at H
      have hmod : k%(2*m+1)=(k-(2*m+1))%(2*m+1) := by
        conv_lhs => rw [show k=k-(2*m+1)+(2*m+1) by omega]
        exact Nat.add_mod_right _ _
      rw [H,ih _ hlt,hmod]

theorem exists_optimal_anchor (m:ℕ) (g:ℕ→ℝ)
    (hp:∀ k,g (k+(2*m+1))=g k) :
    ∃ k<2*m+1,∀ t,pairCost m g k≤pairCost m g t := by
  obtain ⟨k,hk,hmin⟩:=exists_min_image (range (2*m+1)) (pairCost m g)
    (by simp)
  refine ⟨k,mem_range.mp hk,?_⟩
  intro t
  rw [pairCost_mod m g hp t]
  exact hmin _ (mem_range.mpr (Nat.mod_lt _ (by omega)))

private theorem pair_gap_telescope (A:ℕ→ℝ) (k j:ℕ) :
    (∑ t∈range j,((A (k+2*t+1)-A (k+2*t))+
      (A (k+2*t+2)-A (k+2*t+1))))=A (k+2*j)-A k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,show k+2*(j+1)=k+2*j+2 by omega]
    ring

/-- Prefix endpoint inequality from an optimal cyclic anchor. -/
theorem optimal_prefix_endpoint (m:ℕ) (A:ℕ→ℝ) (P:ℝ)
    (hA:∀ k,A (k+(2*m+1))=A k+P) (k:ℕ)
    (hmin:∀ t,pairCost m (fun u=>A (u+1)-A u) k≤
      pairCost m (fun u=>A (u+1)-A u) t) (j:ℕ) :
    2*(∑ t∈range j,(A (k+2*t+2)-A (k+2*t+1)))≤A (k+2*j)-A k := by
  let g:ℕ→ℝ:=fun u=>A (u+1)-A u
  have hp (u:ℕ):g (u+(2*m+1))=g u := by
    unfold g
    rw [show u+(2*m+1)+1=u+1+(2*m+1) by omega,hA,hA]
    ring
  have H:=pairCost_shift m g hp k j
  have hm:=hmin (k+2*j)
  change pairCost m g k≤pairCost m g (k+2*j) at hm
  rw [sum_sub_distrib] at H
  have ht:=pair_gap_telescope A k j
  rw [sum_add_distrib] at ht
  change 2*(∑ t∈range j,g (k+2*t+1))≤A (k+2*j)-A k
  change (∑ t∈range j,g (k+2*t))+(∑ t∈range j,g (k+2*t+1))=A (k+2*j)-A k at ht
  linarith

/-- Suffix endpoint inequality, expressed in the reflected order. -/
theorem optimal_suffix_endpoint (m:ℕ) (A:ℕ→ℝ) (P:ℝ)
    (hA:∀ k,A (k+(2*m+1))=A k+P) (k:ℕ)
    (hmin:∀ t,pairCost m (fun u=>A (u+1)-A u) k≤
      pairCost m (fun u=>A (u+1)-A u) t) (j:ℕ) (hj:j≤m) :
    2*(∑ t∈range j,(A (k+(2*m+1)-(2*t+1))-A (k+(2*m+1)-(2*t+2))))≤
      A (k+(2*m+1))-A (k+(2*m+1)-2*j) := by
  let g:ℕ→ℝ:=fun u=>A (u+1)-A u
  let p:=k+(2*m+1)-2*j
  have hp (u:ℕ):g (u+(2*m+1))=g u := by
    unfold g
    rw [show u+(2*m+1)+1=u+1+(2*m+1) by omega,hA,hA]
    ring
  have H:=pairCost_shift m g hp p j
  have hpk:p+2*j=k+(2*m+1):=by dsimp [p]; omega
  rw [hpk,pairCost_period m g hp k,sum_sub_distrib] at H
  have hm:=hmin p
  change pairCost m g k≤pairCost m g p at hm
  have ht:=pair_gap_telescope A p j
  rw [sum_add_distrib,hpk] at ht
  change (∑ t∈range j,g (p+2*t))+(∑ t∈range j,g (p+2*t+1))=A (k+(2*m+1))-A p at ht
  have hs : (∑t∈range j,(A (k+(2*m+1)-(2*t+1))-A (k+(2*m+1)-(2*t+2))))=
      ∑ t∈range j,g (p+2*t) := by
    rw [←sum_range_reflect (fun t=>g (p+2*t)) j]
    apply sum_congr rfl
    intro t ht
    have Ht:=mem_range.mp ht
    unfold g p
    have E₁:k+(2*m+1)-(2*t+1)=k+(2*m+1)-2*j+2*(j-1-t)+1:=by omega
    have E₂:k+(2*m+1)-(2*t+2)=k+(2*m+1)-2*j+2*(j-1-t):=by omega
    rw [E₁,E₂]
  rw [hs]
  change 2*(∑ t∈range j,g (p+2*t))≤A (k+(2*m+1))-A p
  linarith

/-- The clamped prefix length of an indexed interval family. -/
def prefixLength (m:ℕ) (lo hi:Fin m→ℝ) (s:ℝ) : ℝ :=
  ∑ i,max 0 (min s (hi i)-lo i)

private theorem clamped_prefix_bound (k:ℕ) (l h:ℕ→ℝ) (s:ℝ)
    (hs:0≤s) (hl:∀i<k,l i≤h i)
    (hends:∀ j<k,2*(∑ i∈range (j+1),(h i-l i))≤h j) :
    2*(∑ i∈range k,max 0 (min s (h i)-l i))≤s := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [sum_range_succ]
    by_cases H:s≤l k
    · have hzero:max 0 (min s (h k)-l k)=0:=max_eq_left (by linarith [min_le_left s (h k)])
      rw [hzero,add_zero]
      exact ih (fun i hi=>hl i (by omega)) (fun j hj=>hends j (by omega))
    · have hpre:(∑ i∈range k,max 0 (min s (h i)-l i))≤∑ i∈range k,(h i-l i) := by
        apply sum_le_sum
        intro i hi
        exact max_le (sub_nonneg.mpr (hl i (by have:=mem_range.mp hi; omega)))
          (sub_le_sub_right (min_le_right s (h i)) _)
      have hhk:=hl k (by omega)
      have he:=hends k (by omega)
      rw [sum_range_succ] at he
      have Hpos:0≤min s (h k)-l k:=sub_nonneg.mpr (le_min (le_of_not_ge H) hhk)
      rw [max_eq_right Hpos]
      by_cases hs':s≤h k
      · rw [min_eq_left hs']
        linarith
      · rw [min_eq_right (le_of_not_ge hs')]
        linarith

/-- Prefix and reflected suffix bounds on literal paired intervals. -/
theorem optimal_interval_bounds (m:ℕ) (A:ℕ→ℝ) (P:ℝ)
    (hA:∀ k,A (k+(2*m+1))=A k+P) (hmono:Monotone A) (k:ℕ)
    (hmin:∀ t,pairCost m (fun u=>A (u+1)-A u) k≤
      pairCost m (fun u=>A (u+1)-A u) t) :
    let lo:Fin m→ℝ:=fun j=>A (k+2*j.val+1)-A k
    let hi:Fin m→ℝ:=fun j=>A (k+2*j.val+2)-A k
    (∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤P ∧ hi j≤2*lo j ∧ P-lo j≤2*(P-hi j)) ∧
    (∀ i j,i<j→hi i≤lo j) ∧
    (∀ s:ℝ,0≤s→2*prefixLength m lo hi s≤s) ∧
    (∀ s:ℝ,0≤s→2*prefixLength m (fun j=>P-hi j) (fun j=>P-lo j) s≤s) := by
  dsimp only
  let l:ℕ→ℝ:=fun j=>A (k+2*j+1)-A k
  let h:ℕ→ℝ:=fun j=>A (k+2*j+2)-A k
  let lR:ℕ→ℝ:=fun j=>A (k+(2*m+1))-A (k+(2*m+1)-(2*j+1))
  let hR:ℕ→ℝ:=fun j=>A (k+(2*m+1))-A (k+(2*m+1)-(2*j+2))
  have hl (j:ℕ):l j≤h j:=sub_le_sub_right (hmono (by omega)) _
  have hlen (j:ℕ):h j-l j=A (k+2*j+2)-A (k+2*j+1):=by dsimp [h,l]; ring
  have hlenR (j:ℕ):hR j-lR j=
    A (k+(2*m+1)-(2*j+1))-A (k+(2*m+1)-(2*j+2)):=by dsimp [hR,lR]; ring
  have hEnds (j:ℕ):2*(∑ i∈range (j+1),(h i-l i))≤h j:=by
    simp_rw [hlen]
    simpa [h,show k+2*(j+1)=k+2*j+2 by omega] using
      optimal_prefix_endpoint m A P hA k hmin (j+1)
  have hEndsR (j:ℕ)(hj:j<m):2*(∑ i∈range (j+1),(hR i-lR i))≤hR j:=by
    simp_rw [hlenR]
    simpa [hR,show 2*(j+1)=2*j+2 by omega] using
      optimal_suffix_endpoint m A P hA k hmin (j+1) (by omega)
  have hLR (j:ℕ):lR j≤hR j:=sub_le_sub_left (hmono (by omega)) _
  have hprefix (s:ℝ)(hs:0≤s):2*(∑ i∈range m,max 0 (min s (h i)-l i))≤s:=
    clamped_prefix_bound m l h s hs (fun i _=>hl i) (fun j _=>hEnds j)
  have hsuffix (s:ℝ)(hs:0≤s):2*(∑ i∈range m,max 0 (min s (hR i)-lR i))≤s:=
    clamped_prefix_bound m lR hR s hs (fun i _=>hLR i) hEndsR
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have hj:=j.isLt
    have H0:0≤l j.val:=sub_nonneg.mpr (hmono (by omega))
    have H1:h j.val≤P:=by
      have H:=hmono (show k+2*j.val+2≤k+(2*m+1) by omega)
      dsimp [h]
      linarith [hA k]
    have H2:2*(h j.val-l j.val)≤h j.val:=by
      have H:=hEnds j.val
      rw [sum_range_succ] at H
      have hnon:0≤∑ i∈range j.val,(h i-l i):=sum_nonneg fun i _=>sub_nonneg.mpr (hl i)
      linarith
    have H3:2*(hR (m-1-j.val)-lR (m-1-j.val))≤hR (m-1-j.val):=by
      have H:=hEndsR (m-1-j.val) (by omega)
      rw [sum_range_succ] at H
      have hnon:0≤∑ i∈range (m-1-j.val),(hR i-lR i):=sum_nonneg fun i _=>sub_nonneg.mpr (hLR i)
      linarith
    have E₁:lR (m-1-j.val)=P-h j.val:=by
      dsimp [lR,h]
      rw [show k+(2*m+1)-(2*(m-1-j.val)+1)=k+2*j.val+2 by omega,hA]
      ring
    have E₂:hR (m-1-j.val)=P-l j.val:=by
      dsimp [hR,l]
      rw [show k+(2*m+1)-(2*(m-1-j.val)+2)=k+2*j.val+1 by omega,hA]
      ring
    rw [E₁,E₂] at H3
    exact ⟨H0,hl _,H1,by linarith,by linarith⟩
  · intro i j hij
    exact sub_le_sub_right (hmono (by have hij':i.val<j.val:=hij;omega)) _
  · intro s hs
    unfold prefixLength
    change 2*(∑ i:Fin m,(fun j:ℕ=>max 0 (min s (h j)-l j)) i.val)≤s
    rw [Fin.sum_univ_eq_sum_range (fun j=>max 0 (min s (h j)-l j))]
    exact hprefix s hs
  · intro s hs
    unfold prefixLength
    change 2*(∑ i:Fin m,(fun j:ℕ=>max 0 (min s (P-(A (k+2*j+1)-A k))-
      (P-(A (k+2*j+2)-A k)))) i.val)≤s
    rw [Fin.sum_univ_eq_sum_range (fun j=>max 0 (min s (P-(A (k+2*j+1)-A k))-
      (P-(A (k+2*j+2)-A k))))]
    -- Replace reflected prefix terms by the original-index suffix terms.
    have he : (∑i∈range m,max 0 (min s (P-(A (k+2*i+1)-A k))-
        (P-(A (k+2*i+2)-A k))))=
        ∑ i∈range m,max 0 (min s (hR (m-1-i))-lR (m-1-i)) := by
      apply sum_congr rfl
      intro i hi
      have hi':=mem_range.mp hi
      dsimp [hR,lR]
      rw [show k+(2*m+1)-(2*(m-1-i)+2)=k+2*i+1 by omega,
        show k+(2*m+1)-(2*(m-1-i)+1)=k+2*i+2 by omega,hA]
      congr 1; ring_nf
    rw [he,sum_range_reflect (fun i=>max 0 (min s (hR i)-lR i)) m]
    exact hsuffix s hs


/-- The nondecreasing lift of sorted points on the projective circle. -/
def liftedAngle {n:ℕ} (hn:0<n) (t:Fin n→ℝ) (P:ℝ) (k:ℕ):ℝ :=
  t ⟨k%n,Nat.mod_lt _ hn⟩ + (k/n:ℕ)*P

theorem liftedAngle_period {n:ℕ} (hn:0<n) (t:Fin n→ℝ) (P:ℝ) (k:ℕ) :
    liftedAngle hn t P (k+n)=liftedAngle hn t P k+P := by
  unfold liftedAngle
  have he : (⟨(k+n)%n,Nat.mod_lt _ hn⟩:Fin n)=⟨k%n,Nat.mod_lt _ hn⟩:=
    Fin.ext (Nat.add_mod_right _ _)
  rw [he,Nat.add_div_right _ hn,Nat.cast_add,Nat.cast_one]
  ring

theorem liftedAngle_monotone {n:ℕ} (hn:0<n) (t:Fin n→ℝ) (P:ℝ)
    (ht:Monotone t) (hbound:∀i,0≤t i ∧ t i≤P) (hP:0≤P) :
    Monotone (liftedAngle hn t P) := by
  intro i j hij
  have hd : i/n≤j/n := Nat.div_le_div_right hij
  by_cases H:i/n=j/n
  · have H1:=Nat.mod_add_div i n
    have H2:=Nat.mod_add_div j n
    rw [←H] at H2
    have Hm:i%n≤j%n:=by omega
    unfold liftedAngle
    rw [H]
    have Ht:=ht (show (⟨i%n,Nat.mod_lt i hn⟩:Fin n)≤
      ⟨j%n,Nat.mod_lt j hn⟩ from Hm)
    linarith
  · have hd':i/n+1≤j/n:=by omega
    have hdR : ((i/n:ℕ):ℝ)+1≤(j/n:ℕ):=by exact_mod_cast hd'
    have hmul:=mul_le_mul_of_nonneg_right hdR hP
    unfold liftedAngle
    linarith [(hbound ⟨i%n,Nat.mod_lt i hn⟩).2,(hbound ⟨j%n,Nat.mod_lt j hn⟩).1]

private def cyclicShift {n:ℕ}(hn:0<n)(k:ℕ)(hk:k<n):Equiv.Perm (Fin n):=
  Equiv.ofBijective (fun i:Fin n=> (⟨(k+i.val)%n,Nat.mod_lt _ hn⟩:Fin n))
    (Function.Injective.bijective_of_finite (by
      intro i j he
      have hh:(k+i.val)%n=(k+j.val)%n:=congrArg Fin.val he
      apply Fin.ext
      have hi:=i.isLt
      have hj:=j.isLt
      by_cases hI:k+i.val<n
      · rw [Nat.mod_eq_of_lt hI] at hh
        by_cases hJ:k+j.val<n
        · rw [Nat.mod_eq_of_lt hJ] at hh
          omega
        · rw [Nat.mod_eq_sub_mod (le_of_not_gt hJ),Nat.mod_eq_of_lt (by omega)] at hh
          omega
      · rw [Nat.mod_eq_sub_mod (le_of_not_gt hI),Nat.mod_eq_of_lt (by omega)] at hh
        by_cases hJ:k+j.val<n
        · rw [Nat.mod_eq_of_lt hJ] at hh
          omega
        · rw [Nat.mod_eq_sub_mod (le_of_not_gt hJ),Nat.mod_eq_of_lt (by omega)] at hh
          omega))

/-- Li's minimizing consecutive projective pairing, retaining labels and
zero-length arcs. The last lift angle is the anchor's copy at π. -/
theorem optimal_projective_pairing (m:ℕ) (θ:Fin (2*m+1)→ℝ)
    (hθ:∀i,0≤θ i ∧ θ i<Real.pi) :
    ∃ (e:Equiv.Perm (Fin (2*m+1))) (β:ℕ→ℝ) (f:Fin (2*m+1)→Bool),
      β 0=0 ∧ β (2*m+1)=Real.pi ∧ Monotone β ∧
      (∀i,β i.val=θ (e i)-θ (e 0)+(if f i then Real.pi else 0)) ∧
      let lo:Fin m→ℝ:=fun j=>β (2*j.val+1)
      let hi:Fin m→ℝ:=fun j=>β (2*j.val+2)
      (∀ j,0≤lo j ∧ lo j≤hi j ∧ hi j≤Real.pi ∧ hi j≤2*lo j ∧
        Real.pi-lo j≤2*(Real.pi-hi j)) ∧
      (∀ i j,i<j→hi i≤lo j) ∧
      (∀ s:ℝ,0≤s→2*prefixLength m lo hi s≤s) ∧
      (∀ s:ℝ,0≤s→2*prefixLength m (fun j=>Real.pi-hi j) (fun j=>Real.pi-lo j) s≤s) := by
  let n:=2*m+1
  have hn:0<n:=by dsimp [n]; omega
  let σ:=Tuple.sort θ
  let t:Fin n→ℝ:=θ∘σ
  let A:=liftedAngle hn t Real.pi
  let g:ℕ→ℝ:=fun u=>A (u+1)-A u
  have hA (u:ℕ):A (u+(2*m+1))=A u+Real.pi:=liftedAngle_period hn t Real.pi u
  have hp (u:ℕ):g (u+(2*m+1))=g u:=by
    unfold g
    rw [show u+(2*m+1)+1=u+1+(2*m+1) by omega,hA,hA]
    ring
  have hmono : Monotone A := liftedAngle_monotone hn t Real.pi
    (Tuple.monotone_sort θ) (fun i=>⟨(hθ (σ i)).1,(hθ (σ i)).2.le⟩) Real.pi_pos.le
  obtain ⟨k,hk,hmin⟩:=exists_optimal_anchor m g hp
  let e:= (cyclicShift hn k hk).trans σ
  let β:ℕ→ℝ:=fun i=>A (k+i)-A k
  let f:Fin n→Bool:=fun i=>decide (n≤k+i.val)
  refine ⟨e,β,f,by simp [β],?_,?_,?_,?_⟩
  · simp [β,hA]
  · intro i j hij
    exact sub_le_sub_right (hmono (by omega)) _
  · intro i
    have hi:=i.isLt
    have hk' : k<n:=hk
    have H0:A k=θ (e 0):=by
      unfold A liftedAngle e cyclicShift
      simp [t,Nat.div_eq_of_lt hk']
    have H1: t ⟨(k+i.val)%n,Nat.mod_lt _ hn⟩=θ (e i):=rfl
    change A (k+i.val)-A k=θ (e i)-θ (e 0)+(if f i then Real.pi else 0)
    rw [H0]
    change t ⟨(k+i.val)%n,Nat.mod_lt _ hn⟩+((k+i.val)/n:ℕ)*Real.pi-
      θ (e 0)=θ (e i)-θ (e 0)+(if f i then Real.pi else 0)
    rw [H1]
    by_cases hw:k+i.val<n
    · simp [f,Nat.div_eq_of_lt hw,not_le_of_gt hw]
    · have hdiv:(k+i.val)/n=1:=by
        conv_lhs=>rw [show k+i.val=(k+i.val-n)+n by omega]
        rw [Nat.add_div_right _ hn,Nat.div_eq_of_lt (by omega)]
      simp [f,le_of_not_gt hw,hdiv]
      ring
  · exact optimal_interval_bounds m A Real.pi hA hmono k hmin

theorem interval_total_le_half (m:ℕ) (lo hi:Fin m→ℝ) (P:ℝ)
    (hlohi:∀j,lo j≤hi j) (hhi:∀j,hi j≤P)
    (hbound:2*prefixLength m lo hi P≤P) :
    (∑j:Fin m,(hi j-lo j))≤P/2 := by
  have H:prefixLength m lo hi P=∑j:Fin m,(hi j-lo j) := by
    unfold prefixLength
    apply sum_congr rfl
    intro j _
    rw [min_eq_right (hhi j),max_eq_right (sub_nonneg.mpr (hlohi j))]
  rw [H] at hbound
  linarith

#print axioms interval_total_le_half
#print axioms optimal_projective_pairing
#print axioms exists_optimal_anchor
#print axioms optimal_prefix_endpoint
#print axioms optimal_suffix_endpoint
#print axioms optimal_interval_bounds
end
end RLONearCritical
