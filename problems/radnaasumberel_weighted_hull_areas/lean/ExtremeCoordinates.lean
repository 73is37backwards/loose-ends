module

public import problems.radnaasumberel_weighted_hull_areas.lean.SlideEndpoint

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set
namespace Radnaasumberel

def sqNorm (p:P) : ℝ := p.1^2+p.2^2
def height (b q:P) : ℝ := -(b.1*(q.1-b.1)+b.2*(q.2-b.2))
def skew (b q:P) : ℝ := det b (q-b)
def slope (b q:P) : ℝ := skew b q / height b q

lemma sqNorm_pos {p:P} (hp:p≠0) : 0<sqNorm p := by
  by_contra! h
  have h1:p.1^2=0:=by unfold sqNorm at h; nlinarith
  have h2:p.2^2=0:=by unfold sqNorm at h; nlinarith
  apply hp
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero]
  · nlinarith
  · nlinarith

lemma height_pos {b q:P} (hb:sqNorm q≤sqNorm b) (hqb:q≠b) : 0<height b q := by
  have H:sqNorm (q-b)>0 := sqNorm_pos (sub_ne_zero.mpr hqb)
  simp [sqNorm] at hb H
  unfold height
  nlinarith

lemma slope_diff (b p q:P) : height b p * skew b q - skew b p * height b q =
    -sqNorm b * orient b p q := by
  simp [height,skew,det,sqNorm,orient]; ring

lemma orient_zero_ray {b p q:P} (h:orient b p q=0) :
    height b q • (p-b) = height b p • (q-b) := by
  simp only [orient,det,Prod.fst_sub,Prod.snd_sub] at h
  ext <;> simp [height]
  · linear_combination -(b.2)*h
  · linear_combination b.1*h

lemma equal_slope_orient {b p q:P} (hb:b≠0) (hp:0<height b p) (hq:0<height b q)
    (h:slope b p=slope b q) : orient b p q=0 := by
  have he:skew b p * height b q = skew b q * height b p :=
    (div_eq_div_iff hp.ne' hq.ne').mp h
  have H:=slope_diff b p q
  have H2:-sqNorm b * orient b p q=0:=by linarith
  exact (mul_eq_zero.mp H2).resolve_left (neg_ne_zero.mpr (sqNorm_pos hb).ne')

lemma slope_strict_orient {b p q:P} (hb:b≠0) (hp:0<height b p) (hq:0<height b q)
    (h:slope b p<slope b q) : orient b p q<0 := by
  have he:skew b p * height b q < skew b q * height b p :=
    (div_lt_div_iff₀ hp hq).mp h
  have H:=slope_diff b p q
  have H2:0<sqNorm b * (-orient b p q):=by linarith
  exact neg_pos.mp ((mul_pos_iff_of_pos_left (sqNorm_pos hb)).mp H2)

lemma segment_of_orient_zero {b p q:P} (hp:0<height b p) (hq:height b p≤height b q)
    (h:orient b p q=0) : p∈segment ℝ b q := by
  have hq0:0<height b q:=hp.trans_le hq
  let a:=height b p/height b q
  have ha0:0≤a:=div_nonneg hp.le hq0.le
  have ha1:a≤1:=(div_le_one hq0).mpr hq
  have H:=orient_zero_ray h
  have H2:p-b = a • (q-b) := by
    ext
    · have h1 := congrArg Prod.fst H
      simp only [Prod.smul_fst,smul_eq_mul] at h1 ⊢
      unfold a;field_simp [hq0.ne']; nlinarith
    · have h1 := congrArg Prod.snd H
      simp only [Prod.smul_snd,smul_eq_mul] at h1 ⊢
      unfold a;field_simp [hq0.ne']; nlinarith
  refine ⟨1-a,a,sub_nonneg.mpr ha1,ha0,by ring,?_⟩
  rw [← sub_add_cancel p b,H2,smul_sub,sub_smul,one_smul]
  abel

lemma slope_inj_of_irredundant {S:Finset P} {b:P} (hb:b∈S) (hb0:b≠0)
    (hirr:∀q∈S,q∉convexHull ℝ (↑(S.erase q):Set P))
    (hpos:∀q∈S.erase b,0<height b q) {p q:P} (hp:p∈S.erase b) (hq:q∈S.erase b)
    (h:slope b p=slope b q) : p=q := by
  classical
  by_contra hne
  have hor:=equal_slope_orient hb0 (hpos p hp) (hpos q hq) h
  have hps: p∈S:=(Finset.mem_erase.mp hp).2
  have hqs: q∈S:=(Finset.mem_erase.mp hq).2
  by_cases he : height b p≤height b q
  · apply hirr p hps
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1.symm,hb⟩))
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hqs⟩))
      (segment_of_orient_zero (hpos p hp) he hor)
  · apply hirr q hqs
    have hor':orient b q p=0:=by
      simp [orient,det] at hor ⊢;linear_combination -hor
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm,hb⟩))
      (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hne,hps⟩))
      (segment_of_orient_zero (hpos q hq) (le_of_not_ge he) hor')

def coords (b a c p:P) : P :=
  (orient b p c/orient b a c, orient b a p/orient b a c)

lemma coords_reproduce {b a c:P} (h:orient b a c≠0) (p:P) :
    affineCols b a c (coords b a c p)=p := by
  rw [affineCols_apply]
  ext
  · change (orient b p c/orient b a c)*(a.1-b.1)+(orient b a p/orient b a c)*(c.1-b.1)+b.1=p.1
    field_simp [h]
    simp [orient,det];ring
  · change (orient b p c/orient b a c)*(a.2-b.2)+(orient b a p/orient b a c)*(c.2-b.2)+b.2=p.2
    field_simp [h]
    simp [orient,det];ring

lemma coords_b {b a c:P} (_h:orient b a c≠0) : coords b a c b=B 0 := by
  ext <;> simp [coords,orient,det,B]

lemma coords_a {b a c:P} (h:orient b a c≠0) : coords b a c a=A := by
  ext
  · simp [coords,A,h]
  · simp [coords,A,orient,det,mul_comm]

lemma coords_c {b a c:P} (h:orient b a c≠0) : coords b a c c=C := by
  ext
  · simp [coords,C,orient,det,mul_comm]
  · simp [coords,C,h]

lemma coords_inj {b a c:P} (h:orient b a c≠0) : Function.Injective (coords b a c) := by
  intro p q hh
  rw [←coords_reproduce h p,←coords_reproduce h q,hh]

lemma affine_coord_inj {b a c:P} (h:orient b a c≠0) : Function.Injective (affineCols b a c) := by
  intro x y he
  have hf:=congrArg Prod.fst he
  have hg:=congrArg Prod.snd he
  simp [affineCols_apply] at hf hg
  have hx:(x.1-y.1)*orient b a c=0 := by
    simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
    linear_combination (c.2-b.2)*hf-(c.1-b.1)*hg
  have hy:(x.2-y.2)*orient b a c=0 := by
    simp only [orient,det,Prod.fst_sub,Prod.snd_sub]
    linear_combination -(a.2-b.2)*hf+(a.1-b.1)*hg
  ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right h)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right h)

theorem extreme_coords (S:Finset P) (hcard:3<S.card)
    (hirr:∀b∈S,b∉convexHull ℝ (↑(S.erase b):Set P)) :
    ∃ b∈S,∃ a∈S.erase b,∃ c∈(S.erase b).erase a, orient b a c≠0 ∧
      ∀ p∈S.erase b,p≠a→p≠c→0<(coords b a c p).1 ∧ 0<(coords b a c p).2 ∧
        1<level (coords b a c p) := by
  classical
  have hS:S.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨b,hb,hmax⟩:=Finset.exists_max_image S sqNorm hS
  have hT:1<(S.erase b).card:=by rw [Finset.card_erase_of_mem hb];omega
  have hTne:(S.erase b).Nonempty:=Finset.card_pos.mp (by omega)
  have hpos:∀p∈S.erase b,0<height b p:=by
    intro p hp
    exact height_pos (hmax _ (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
  have hb0:b≠0:=by
    intro he
    obtain ⟨q,hq⟩:=hTne
    have H:=hpos q hq
    simp [he,height] at H
  obtain ⟨a,ha,hmin⟩:=Finset.exists_min_image (S.erase b) (slope b) hTne
  obtain ⟨c,hc,hmax'⟩:=Finset.exists_max_image (S.erase b) (slope b) hTne
  have hinj {p q:P} (hp:p∈S.erase b) (hq:q∈S.erase b) (h:slope b p=slope b q) : p=q :=
    slope_inj_of_irredundant hb hb0 hirr hpos hp hq h
  have hac:a≠c:=by
    intro he
    have H:∀q∈S.erase b,q=a:=by
      intro q hq
      apply hinj hq ha
      apply le_antisymm
      · simpa [←he] using hmax' q hq
      · exact hmin q hq
    have hs:S.erase b⊆{a}:=by
      intro q hq
      rw [Finset.mem_singleton]
      exact H q hq
    have hc:=Finset.card_le_card hs
    simp at hc
    omega
  have hacs:slope b a<slope b c:=lt_of_le_of_ne (hmin _ hc) (fun h=>hac (hinj ha hc h))
  have hor:orient b a c<0:=slope_strict_orient hb0 (hpos a ha) (hpos c hc) hacs
  refine ⟨b,hb,a,ha,c,Finset.mem_erase.mpr ⟨hac.symm,hc⟩,hor.ne,?_⟩
  intro p hp hpa hpc
  have ha1:slope b a<slope b p:=lt_of_le_of_ne (hmin _ hp) (fun h=>hpa (hinj ha hp h).symm)
  have hc1:slope b p<slope b c:=lt_of_le_of_ne (hmax' _ hp) (fun h=>hpc (hinj hp hc h))
  have hp1:0<(coords b a c p).1:=div_pos_of_neg_of_neg (slope_strict_orient hb0 (hpos p hp) (hpos c hc) hc1) hor
  have hp2:0<(coords b a c p).2:=div_pos_of_neg_of_neg (slope_strict_orient hb0 (hpos a ha) (hpos p hp) ha1) hor
  refine ⟨hp1,hp2,?_⟩
  by_contra! hple
  have hbase:coords b a c p∈baseTri:=⟨hp1.le,hp2.le,hple⟩
  have hpt:p∈convexHull ℝ ({b,a,c}:Set P):=by
    rw [←affineCols_hull]
    exact ⟨coords b a c p,hbase,coords_reproduce hor.ne p⟩
  apply hirr p (Finset.mem_erase.mp hp).2
  apply convexHull_mono _ hpt
  intro q hq
  simp only [mem_insert_iff,mem_singleton_iff] at hq
  rcases hq with rfl|rfl|rfl
  · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1.symm,hb⟩
  · exact Finset.mem_erase.mpr ⟨hpa.symm,(Finset.mem_erase.mp ha).2⟩
  · exact Finset.mem_erase.mpr ⟨hpc.symm,(Finset.mem_erase.mp hc).2⟩

#print axioms extreme_coords
end Radnaasumberel
