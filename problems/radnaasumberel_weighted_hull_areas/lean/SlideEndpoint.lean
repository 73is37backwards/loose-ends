module

public import problems.radnaasumberel_weighted_hull_areas.lean.NormalizedSlide

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace Radnaasumberel

lemma endpoint_mem_segment_A {q:P} {t:ℝ} (hs:1<level q) (ht:q.2=t*(level q-1)) :
    A∈segment ℝ (B t) q := by
  let s:=level q
  have hs0 : 0<s:=by linarith
  refine ⟨1-1/s,1/s,sub_nonneg.mpr ((div_le_iff₀ hs0).mpr (by linarith)),by positivity,by ring,?_⟩
  ext <;> simp [A,B,div_eq_mul_inv] <;> field_simp [hs0.ne']
  · have hh:q.1+q.2=s:=rfl
    linear_combination -ht+hh
  · linear_combination ht

lemma endpoint_mem_segment_C {q:P} {t:ℝ} (hs:1<level q) (ht:q.1= -t*(level q-1)) :
    C∈segment ℝ (B t) q := by
  let s:=level q
  have hs0:0<s:=by linarith
  refine ⟨1-1/s,1/s,sub_nonneg.mpr ((div_le_iff₀ hs0).mpr (by linarith)),by positivity,by ring,?_⟩
  ext <;> simp [C,B,div_eq_mul_inv] <;> field_simp [hs0.ne']
  · linear_combination ht
  · have hh:q.1+q.2=s:=rfl
    linear_combination -ht+hh

lemma feasible_eq_A (t:ℝ) : feasible t A := by norm_num [feasible,level,A]
lemma feasible_eq_C (t:ℝ) : feasible t C := by norm_num [feasible,level,C]

/-- At one of the endpoints the moving point has better objective and another
    support point becomes redundant, while the hull's area is unchanged. -/
theorem slide_endpoint (S:Finset P) (ha:A∈S) (hc:C∈S) (hcard:2<S.card)
    (h:∀q∈S,q≠A→q≠C→0<q.1 ∧ 0<q.2 ∧ 1<level q)
    (f:ℝ→ℝ) (hf:ConvexOn ℝ univ f) :
    ∃ t:ℝ, f 0≤f t ∧ hullArea (insert (B t) (↑S:Set P))=
      hullArea (insert (B 0) (↑S:Set P)) ∧ B t∉S ∧
      ∃ q∈S, q∈convexHull ℝ (insert (B t) (↑(S.erase q):Set P)) := by
  classical
  let T:Finset P:=(S.erase A).erase C
  have hT : T.Nonempty := by
    have H := Finset.card_erase_lt_of_mem ha
    have hC : C∈S.erase A := Finset.mem_erase.mpr ⟨by intro e; have H:=congrArg Prod.fst e; norm_num [A,C] at H,hc⟩
    have H' := Finset.card_erase_of_mem hC
    have h' := Finset.card_erase_of_mem ha
    apply Finset.card_pos.mp
    change 0<((S.erase A).erase C).card
    omega
  have hTm : ∀q∈T,q∈S ∧ q≠A ∧ q≠C := by
    intro q hq
    unfold T at hq
    simp only [Finset.mem_erase] at hq
    exact ⟨hq.2.2,hq.2.1,hq.1⟩
  obtain ⟨pl,hpl,hlo⟩:=Finset.exists_max_image T (fun q=> -q.1/(level q-1)) hT
  obtain ⟨pr,hpr,hhi⟩:=Finset.exists_min_image T (fun q=>q.2/(level q-1)) hT
  let lo:= -pl.1/(level pl-1)
  let hi:= pr.2/(level pr-1)
  have hl : lo<0 := div_neg_of_neg_of_pos (neg_neg_of_pos (h pl (hTm pl hpl).1 (hTm pl hpl).2.1 (hTm pl hpl).2.2).1)
    (sub_pos.mpr (h pl (hTm pl hpl).1 (hTm pl hpl).2.1 (hTm pl hpl).2.2).2.2)
  have hr : 0<hi := div_pos (h pr (hTm pr hpr).1 (hTm pr hpr).2.1 (hTm pr hpr).2.2).2.1
    (sub_pos.mpr (h pr (hTm pr hpr).1 (hTm pr hpr).2.1 (hTm pr hpr).2.2).2.2)
  have hb (t:ℝ) (htl:lo≤t) (htr:t≤hi) : ∀q∈S,feasible t q := by
    intro q hq
    by_cases hqa:q=A
    · simpa [hqa] using feasible_eq_A t
    by_cases hqc:q=C
    · simpa [hqc] using feasible_eq_C t
    have ht : q∈T := Finset.mem_erase.mpr ⟨hqc,Finset.mem_erase.mpr ⟨hqa,hq⟩⟩
    have hh:=h q hq hqa hqc
    have h1 := (div_le_iff₀ (sub_pos.mpr hh.2.2)).mp ((hlo q ht).trans htl)
    have h2 := (le_div_iff₀ (sub_pos.mpr hh.2.2)).mp (htr.trans (hhi q ht))
    exact ⟨hh.2.2.le,by linarith,by linarith⟩
  have hu : hullArea (insert (B 0) (↑S:Set P))=hullArea (↑S:Set P)+1/2 :=
    slide_area ha hc (hb 0 hl.le hr.le)
  have hnot (t:ℝ) (htl:lo≤t) (htr:t≤hi) : B t∉S := by
    intro H
    have H2:=(hb t htl htr _ H).1
    rw [level_B] at H2
    norm_num at H2
  have hredL : C∈convexHull ℝ (insert (B lo) (↑(S.erase C):Set P)) := by
    have hh := h pl (hTm pl hpl).1 (hTm pl hpl).2.1 (hTm pl hpl).2.2
    have he:pl.1= -lo*(level pl-1) := by
      unfold lo; field_simp [ne_of_gt (sub_pos.mpr hh.2.2)]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (Finset.mem_erase.mpr ⟨(hTm pl hpl).2.2,(hTm pl hpl).1⟩)))
      (endpoint_mem_segment_C hh.2.2 he)
  have hredR : A∈convexHull ℝ (insert (B hi) (↑(S.erase A):Set P)) := by
    have hh := h pr (hTm pr hpr).1 (hTm pr hpr).2.1 (hTm pr hpr).2.2
    have he:pr.2=hi*(level pr-1) := by
      unfold hi; field_simp [ne_of_gt (sub_pos.mpr hh.2.2)]
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (Finset.mem_erase.mpr ⟨(hTm pr hpr).2.1,(hTm pr hpr).1⟩)))
      (endpoint_mem_segment_A hh.2.2 he)
  have hbetter : f 0≤f lo ∨ f 0≤f hi := by
    have hd:0<hi-lo:=by linarith
    have he : hi/(hi-lo) * lo + (-lo)/(hi-lo) * hi=0 := by field_simp [hd.ne']; ring
    have H := hf.2 (mem_univ lo) (mem_univ hi) (div_nonneg hr.le hd.le)
      (div_nonneg (neg_nonneg.mpr hl.le) hd.le)
      (by rw [←add_div]; field_simp [hd.ne']; ring : hi/(hi-lo)+(-lo)/(hi-lo)=1)
    change f (hi/(hi-lo)*lo+(-lo)/(hi-lo)*hi)≤hi/(hi-lo)*f lo+(-lo)/(hi-lo)*f hi at H
    rw [he] at H
    by_contra! hbad
    have H1 := mul_lt_mul_of_pos_left hbad.1 (div_pos hr hd)
    have H2 := mul_lt_mul_of_pos_left hbad.2 (div_pos (neg_pos.mpr hl) hd)
    have H3 : hi/(hi-lo)*f 0+(-lo)/(hi-lo)*f 0=f 0 := by
      rw [←add_mul,←add_div]; field_simp [hd.ne'];ring
    linarith
  rcases hbetter with hlb|hrb
  · refine ⟨lo,hlb,?_,hnot lo le_rfl (hl.le.trans hr.le),C,hc,hredL⟩
    rw [slide_area ha hc (hb lo le_rfl (hl.le.trans hr.le)),hu]
  · refine ⟨hi,hrb,?_,hnot hi (hl.le.trans hr.le) le_rfl,A,ha,hredR⟩
    rw [slide_area ha hc (hb hi (hl.le.trans hr.le) le_rfl),hu]

#print axioms slide_endpoint
end Radnaasumberel
