module
public import problems.hollom_portier_souza_near_critical.lean.ChordGeometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fin.Rev
@[expose] public section

namespace RLONearCritical
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Prefix weight indexed by the natural cutoff, including cutoff zero. -/
def prefixWeight {m:ℕ} (w:Fin m→ℝ) (k:ℕ):ℝ :=
  ∑ i∈univ.filter (fun i:Fin m=>i.val < k),w i

private theorem prefixWeight_succ {m:ℕ}(w:Fin m→ℝ)(i:Fin m):
    prefixWeight w (i.val+1)=prefixWeight w i.val+w i:=by
  have H : univ.filter (fun j:Fin m=>j.val < i.val+1)=
      insert i (univ.filter (fun j:Fin m=>j.val < i.val)):=by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  unfold prefixWeight
  rw [H,sum_insert (by simp)]
  ring

private theorem prefixWeight_nonneg {m:ℕ}(w:Fin m→ℝ)(h:∀i,0≤w i)(k:ℕ):
    0≤prefixWeight w k:=sum_nonneg (fun i _=>h i)

private theorem prefixWeight_le {m:ℕ}(w v:Fin m→ℝ)(h:∀i,w i≤v i)(k:ℕ):
    prefixWeight w k≤prefixWeight v k:=sum_le_sum (fun i _=>h i)

/-- Equal-length increments of cosine approaching its peak get smaller.
The proof is the difference-to-product identity and monotonicity of sine
on the first quadrant; no integration is involved. -/
theorem cos_peak_increments (γ u v l:ℝ)
    (hγ:γ≤Real.pi/2)(hu:0≤u)(huv:u≤v)(hl:0≤l)(hv:v+l≤γ):
    Real.cos (γ-(v+l))-Real.cos (γ-v)≤
      Real.cos (γ-(u+l))-Real.cos (γ-u):=by
  have H (x:ℝ):Real.cos (γ-(x+l))-Real.cos (γ-x)=
      2*Real.sin (l/2)*Real.sin (γ-x-l/2):=by
    rw [Real.cos_sub_cos,
      show (γ-(x+l)+(γ-x))/2=γ-x-l/2 by ring,
      show (γ-(x+l)-(γ-x))/2=-(l/2) by ring,
      Real.sin_neg]
    ring
  rw [H v,H u]
  apply mul_le_mul_of_nonneg_left
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  · exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith) (by linarith [Real.pi_pos]))

private theorem clip_len_le (γ lo hi:ℝ)(h:lo≤hi):
    min γ hi-min γ lo≤hi-lo:=by
  by_cases h1:hi≤γ
  · rw [min_eq_right h1,min_eq_right (h.trans h1)]
  · by_cases h2:lo≤γ
    · rw [min_eq_left (le_of_lt (not_le.mp h1)),min_eq_right h2]
      linarith
    · rw [min_eq_left (le_of_lt (not_le.mp h1)),min_eq_left (le_of_lt (not_le.mp h2))]
      linarith

/-- Finite half-density inequality for any subfamily and any peak in
the first quadrant. For each nontrivial clipped interval, compress two
copies of it into earlier slots, whose total endpoint is at most the
original right endpoint. The expanded increments telescope. -/
theorem clipped_prefix_cos {m:ℕ}(lo hi:Fin m→ℝ)
    (hangle:∀ i,0≤lo i∧lo i≤hi i∧hi i≤Real.pi)
    (hprefix:∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi i-lo i))≤hi j)
    (γ:ℝ)(_hγ0:0≤γ)(hγ:γ≤Real.pi/2)(J:Finset (Fin m)):
    2*(∑ i∈J,(Real.cos (γ-min γ (hi i))-Real.cos (γ-min γ (lo i))))≤1-Real.cos γ:=by
  let w : Fin m→ℝ:=fun i=>if i∈J then min γ (hi i)-min γ (lo i) else 0
  let g : Fin m→ℝ:=fun i=>if i∈J then
    Real.cos (γ-min γ (hi i))-Real.cos (γ-min γ (lo i)) else 0
  let v : Fin m→ℝ:=fun i=>hi i-lo i
  have hw:∀i,0≤w i:=by
    intro i
    by_cases h:i∈J
    · simp only [w,h,ite_true]
      exact sub_nonneg.mpr (min_le_min_left γ (hangle i).2.1)
    · simp [w,h]
  have hwv:∀i,w i≤v i:=by
    intro i
    by_cases h:i∈J
    · exact (ite_eq_left h).trans_le (clip_len_le γ (lo i) (hi i) (hangle i).2.1)
    · exact (ite_eq_right h).trans_le (sub_nonneg.mpr (hangle i).2.1)
  have horig (i:Fin m): 2*prefixWeight v (i.val+1)≤hi i:=by
    have H : univ.filter (fun j:Fin m=>j.val < i.val+1)=
        univ.filter (fun j:Fin m=>j ≤ i):=by
      ext j
      simp only [mem_filter,mem_univ,true_and,Fin.le_def]
      omega
    unfold prefixWeight
    rw [H]
    exact hprefix i
  have hwise (i:Fin m):2*g i≤
      Real.cos (γ-2*prefixWeight w (i.val+1))-
        Real.cos (γ-2*prefixWeight w i.val):=by
    by_cases hz:w i=0
    · have hgz:g i=0:=by
        by_cases h:i∈J
        · have H:min γ (hi i)=min γ (lo i):=sub_eq_zero.mp (by simpa [w,h] using hz)
          simp [g,h,H]
        · simp [g,h]
      rw [hgz,prefixWeight_succ,hz,add_zero,mul_zero,sub_self]
    · have hp:0<w i:=lt_of_le_of_ne (hw i) (Ne.symm hz)
      have hJi:i∈J:=by
        by_contra hn
        simp [w,hn] at hp
      have hloγ:lo i<γ:=by
        by_contra hn
        have hh:γ≤hi i:=(le_of_not_gt hn).trans (hangle i).2.1
        simp [w,hJi,min_eq_left (le_of_not_gt hn),min_eq_left hh] at hp
      have hwi:w i=min γ (hi i)-lo i:=by simp [w,hJi,min_eq_right hloγ.le]
      have hP:2*prefixWeight w (i.val+1)≤min γ (hi i):=by
        have H:=horig i
        have Hv:=prefixWeight_le w v hwv i.val
        rw [prefixWeight_succ] at H ⊢
        change 2*(prefixWeight v i.val+(hi i-lo i))≤hi i at H
        linarith [hwi,min_le_right γ (hi i)]
      let p:=2*prefixWeight w i.val
      let l:=w i
      have hp0:0≤p:=mul_nonneg (by norm_num) (prefixWeight_nonneg w hw _)
      have hp2:p+2*l≤min γ (hi i):=by
        rw [prefixWeight_succ] at hP
        unfold p l
        linarith
      have hpl:p+l≤lo i:=by linarith [hwi]
      have hg:g i=Real.cos (γ-min γ (hi i))-Real.cos (γ-lo i):=by
        simp [g,hJi,min_eq_right hloγ.le]
      have hv1:lo i+l=min γ (hi i):=by unfold l; linarith [hwi]
      have hv2:lo i+l≤γ:=by rw [hv1]; exact min_le_left _ _
      have H1:=cos_peak_increments γ p (lo i) l hγ hp0 (by linarith [hw i])
        (hw i) hv2
      have H2:=cos_peak_increments γ (p+l) (lo i) l hγ (by linarith [hw i]) hpl
        (hw i) hv2
      rw [hv1] at H1 H2
      rw [show p+l+l=p+2*l by ring] at H2
      rw [prefixWeight_succ]
      change 2*g i≤Real.cos (γ-2*(prefixWeight w i.val+w i))-Real.cos (γ-p)
      rw [show 2*(prefixWeight w i.val+w i)=p+2*l by unfold p l; ring]
      linarith [hg,H1,H2]
  have hsumg:(∑ i,g i)=∑ i∈J,(Real.cos (γ-min γ (hi i))-Real.cos (γ-min γ (lo i))):=by
    unfold g
    rw [←sum_filter]
    simp
  have htel:(∑ i:Fin m,(Real.cos (γ-2*prefixWeight w (i.val+1))-
        Real.cos (γ-2*prefixWeight w i.val)))=
      Real.cos (γ-2*prefixWeight w m)-Real.cos γ:=by
    rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>Real.cos (γ-2*prefixWeight w (i+1))-
        Real.cos (γ-2*prefixWeight w i))]
    let F:ℕ→ℝ:=fun i=>Real.cos (γ-2*prefixWeight w i)
    change (∑ i∈range m,(F (i+1)-F i))=F m-Real.cos γ
    rw [sum_range_sub F m]
    simp [F,prefixWeight]
  rw [←hsumg,mul_sum]
  calc
    _ ≤ _ := sum_le_sum (fun i _=>hwise i)
    _ = _ := htel
    _ ≤ _ := sub_le_sub_right (Real.cos_le_one _) _

/-- Clipping an interval to the first-quadrant peak cannot decrease
its cosine increment; the omitted descending portion is nonpositive. -/
theorem cos_peak_clip (γ lo hi:ℝ)
    (hγ0:0≤γ)(_hlo:0≤lo)(h:lo≤hi)(hhi:hi≤Real.pi):
    Real.cos (γ-hi)-Real.cos (γ-lo)≤
      Real.cos (γ-min γ hi)-Real.cos (γ-min γ lo):=by
  by_cases h1:hi≤γ
  · rw [min_eq_right h1,min_eq_right (h.trans h1)]
  · by_cases h2:lo≤γ
    · rw [min_eq_left (le_of_lt (not_le.mp h1)),min_eq_right h2,sub_self,Real.cos_zero]
      linarith [Real.cos_le_one (γ-hi)]
    · have hγlo:γ≤lo:=le_of_lt (not_le.mp h2)
      have hγhi:γ≤hi:=hγlo.trans h
      rw [min_eq_left hγhi,min_eq_left hγlo,sub_self]
      have H:=Real.cos_le_cos_of_nonneg_of_le_pi (x:=lo-γ) (y:=hi-γ)
        (by linarith) (by linarith) (by linarith)
      rw [show lo-γ=-(γ-lo) by ring,show hi-γ=-(γ-hi) by ring,Real.cos_neg,Real.cos_neg] at H
      linarith

/-- The finite weighted support inequality along every first-quadrant
direction, for an arbitrary chosen subfamily. -/
theorem prefix_support {m:ℕ}(lo hi:Fin m→ℝ)
    (hangle:∀i,0≤lo i∧lo i≤hi i∧hi i≤Real.pi)
    (hprefix:∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi i-lo i))≤hi j)
    (J:Finset (Fin m))(γ:ℝ)(hγ0:0≤γ)(hγ:γ≤Real.pi/2):
    2*(∑ i∈J,chordB lo hi i)*Real.sin γ+
      (1-2*(∑ i∈J,chordA lo hi i))*Real.cos γ≤1:=by
  have hclip:=clipped_prefix_cos lo hi hangle hprefix γ hγ0 hγ J
  have hsum:(∑ i∈J,(Real.cos (γ-hi i)-Real.cos (γ-lo i)))≤
      ∑ i∈J,(Real.cos (γ-min γ (hi i))-Real.cos (γ-min γ (lo i))):=
    sum_le_sum (fun i _=>cos_peak_clip γ (lo i) (hi i) hγ0 (hangle i).1
      (hangle i).2.1 (hangle i).2.2)
  have heq:(∑ i∈J,(Real.cos (γ-hi i)-Real.cos (γ-lo i)))=
      (∑ i∈J,chordB lo hi i)*Real.sin γ-(∑ i∈J,chordA lo hi i)*Real.cos γ:=by
    rw [sum_mul,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hiJ
    unfold chordA chordB
    rw [Real.cos_sub,Real.cos_sub]
    ring
  rw [heq] at hsum
  linarith

/-- A nonnegative vector whose scalar product with every first-quadrant
unit vector is at most one lies in the unit disk. -/
theorem first_quadrant_disk (B C:ℝ)(hB:0≤B)(hC:0≤C)
    (H:∀γ:ℝ,0≤γ→γ≤Real.pi/2→B*Real.sin γ+C*Real.cos γ≤1):
    B^2+C^2≤1:=by
  by_cases hz:B^2+C^2=0
  · linarith
  · let r:=Real.sqrt (B^2+C^2)
    have hnonneg:0≤B^2+C^2:=by positivity
    have hr:0<r:=Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg (Ne.symm hz))
    have hr2:r^2=B^2+C^2:=Real.sq_sqrt hnonneg
    have hBr:B≤r:=(sq_le_sq₀ hB hr.le).mp (by linarith [sq_nonneg C])
    have hratio0:0≤B/r:=div_nonneg hB hr.le
    have hratio1:B/r≤1:=(div_le_iff₀ hr).mpr (by simpa using hBr)
    let γ:=Real.arcsin (B/r)
    have hγ0:0≤γ:=Real.arcsin_nonneg.mpr hratio0
    have hγ1:γ≤Real.pi/2:=Real.arcsin_le_pi_div_two _
    have hs:Real.sin γ=B/r:=Real.sin_arcsin (by linarith) hratio1
    have hcos:Real.cos γ=C/r:=by
      change Real.cos (Real.arcsin (B/r))=C/r
      rw [Real.cos_arcsin,Real.sqrt_eq_iff_eq_sq
        (by nlinarith [(sq_le_sq₀ hratio0 zero_le_one).mpr hratio1]) (div_nonneg hC hr.le)]
      field_simp [hr.ne']
      nlinarith [hr2]
    have K:=H γ hγ0 hγ1
    rw [hs,hcos] at K
    have K':(B^2+C^2)/r≤1:=by
      convert K using 1
      ring
    have Kr: B^2+C^2≤r:=by simpa using (div_le_iff₀ hr).mp K'
    have hrl:r≤1:=by
      by_contra hn
      nlinarith [mul_pos hr (sub_pos.mpr (lt_of_not_ge hn))]
    linarith [(sq_le_sq₀ hr.le zero_le_one).mpr hrl]

/-- Li's same-sign displacement property for the nonnegative vertical
class, derived entirely from the finite sorted prefix lengths. -/
theorem prefix_displacement {m:ℕ}(lo hi:Fin m→ℝ)
    (hangle:∀i,0≤lo i∧lo i≤hi i∧hi i≤Real.pi)
    (hprefix:∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi i-lo i))≤hi j)
    (J:Finset (Fin m))(hJ:∀i∈J,0≤chordB lo hi i):
    0≤(∑ i∈J,|chordB lo hi i|) ∧ (∑ i∈J,|chordB lo hi i|)≤1/2 ∧
    2*(∑ i∈J,chordA lo hi i)≥
      1-Real.sqrt (1-(2*(∑ i∈J,|chordB lo hi i|))^2):=by
  have hAbs:(∑ i∈J,|chordB lo hi i|)=∑ i∈J,chordB lo hi i:=
    sum_congr rfl (fun i hi=>abs_of_nonneg (hJ i hi))
  rw [hAbs]
  let A:ℝ:=∑ i∈J,chordA lo hi i
  let B:ℝ:=∑ i∈J,chordB lo hi i
  have hB:0≤B:=sum_nonneg hJ
  have H:=prefix_support lo hi hangle hprefix J (Real.pi/2)
    (by linarith [Real.pi_pos]) le_rfl
  rw [Real.sin_pi_div_two,Real.cos_pi_div_two] at H
  have hBmax:B≤1/2:=by
    change 2*B*1+(1-2*A)*0≤1 at H
    linarith
  refine ⟨hB,hBmax,?_⟩
  change 1-Real.sqrt (1-(2*B)^2)≤2*A
  by_cases hA:1≤2*A
  · linarith [Real.sqrt_nonneg (1-(2*B)^2)]
  · have hC:0≤1-2*A:=by linarith
    have hD:=first_quadrant_disk (2*B) (1-2*A) (by linarith) hC
      (fun γ h0 h1=>prefix_support lo hi hangle hprefix J γ h0 h1)
    have hS:1-2*A≤Real.sqrt (1-(2*B)^2):=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith

/-- Full displacement hypothesis, using the reversed suffix for the
negative vertical class. -/
theorem prefix_suffix_displacement {m:ℕ}(lo hi:Fin m→ℝ)
    (hangle:∀i,0≤lo i∧lo i≤hi i∧hi i≤Real.pi)
    (hprefix:∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi i-lo i))≤hi j)
    (hsuffix:∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>j ≤ i),(hi i-lo i))≤Real.pi - lo j):
    ∀ J:Finset (Fin m),
    ((∀ i∈J,0≤chordB lo hi i)∨(∀ i∈J,chordB lo hi i≤0)) →
    0≤(∑ i∈J,|chordB lo hi i|) ∧ (∑ i∈J,|chordB lo hi i|)≤1/2 ∧
    2*(∑ i∈J,chordA lo hi i)≥
      1-Real.sqrt (1-(2*(∑ i∈J,|chordB lo hi i|))^2):=by
  intro J hJ
  rcases hJ with hp|hn
  · exact prefix_displacement lo hi hangle hprefix J hp
  · let lo' : Fin m→ℝ := fun i=>Real.pi-hi i.rev
    let hi' : Fin m→ℝ := fun i=>Real.pi-lo i.rev
    let J' : Finset (Fin m):=J.map Fin.revPerm.toEmbedding
    have hangle' : ∀i,0≤lo' i∧lo' i≤hi' i∧hi' i≤Real.pi:=by
      intro i
      obtain ⟨h0,h1,h2⟩:=hangle i.rev
      dsimp [lo',hi']
      exact ⟨by linarith,by linarith,by linarith⟩
    have hprefix' : ∀j:Fin m,2*(∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi' i-lo' i))≤hi' j:=by
      intro j
      have hmap : (univ.filter (fun i:Fin m=>i≤j)).map Fin.revPerm.toEmbedding =
          univ.filter (fun i:Fin m=>j.rev ≤ i):=by
        ext i
        constructor
        · intro hi
          obtain ⟨k,hk,rfl⟩:=mem_map.mp hi
          simp only [mem_filter,mem_univ,true_and] at hk ⊢
          exact Fin.rev_le_rev.mpr hk
        · intro hi
          have H:j.rev ≤ i:=(mem_filter.mp hi).2
          refine mem_map.mpr ⟨i.rev,?_,?_⟩
          · simp only [mem_filter,mem_univ,true_and]
            simpa using Fin.rev_le_rev.mpr H
          · exact Fin.rev_rev _
      have hsum : (∑ i∈univ.filter (fun i:Fin m=>i≤j),(hi' i-lo' i))=
          ∑ i∈univ.filter (fun i:Fin m=>j.rev ≤ i),(hi i-lo i):=by
        rw [←hmap,sum_map]
        apply sum_congr rfl
        intro i hiI
        simp [lo',hi']
      rw [hsum]
      exact hsuffix j.rev
    have hJ' : ∀i∈J',0≤chordB lo' hi' i:=by
      intro i hiI
      obtain ⟨j,hj,rfl⟩:=mem_map.mp hiI
      have H:=hn j hj
      unfold chordB at H ⊢
      simpa [lo',hi',Real.sin_pi_sub] using (neg_nonneg.mpr H)
    have H:=prefix_displacement lo' hi' hangle' hprefix' J' hJ'
    have hA : (∑ i∈J',chordA lo' hi' i)=∑ i∈J,chordA lo hi i:=by
      unfold J'
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      unfold chordA
      simp [lo',hi',Real.cos_pi_sub]
      ring
    have hB : (∑ i∈J',|chordB lo' hi' i|)=∑ i∈J,|chordB lo hi i|:=by
      unfold J'
      rw [sum_map]
      apply sum_congr rfl
      intro i _
      unfold chordB
      simp [lo',hi',Real.sin_pi_sub,abs_sub_comm]
    rw [hA,hB] at H
    exact H

#print axioms cos_peak_increments
#print axioms clipped_prefix_cos
#print axioms prefix_support
#print axioms first_quadrant_disk
#print axioms prefix_suffix_displacement

end
end RLONearCritical
