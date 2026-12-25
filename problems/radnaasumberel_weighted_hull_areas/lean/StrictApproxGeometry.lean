module

public import problems.radnaasumberel_weighted_hull_areas.lean.GeometryStep

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory
open scoped Topology
namespace Radnaasumberel

/-- A fixed affine parabola through (0,0), (1,0), (0,1). -/
def parabola (x:ℝ) : P := (2*x-x^2,(x^2-x)/2)

lemma parabola0 : parabola 0=B 0 := by norm_num [parabola,B]
lemma parabola1 : parabola 1=A := by norm_num [parabola,A]
lemma parabola2 : parabola 2=C := by norm_num [parabola,C]
lemma parabola_continuous : Continuous parabola := by unfold parabola;fun_prop

lemma parabola_injective : Function.Injective parabola := by
  intro x y he
  have H1:=congrArg Prod.fst he
  have H2:=congrArg Prod.snd he
  simp [parabola] at H1 H2
  linarith

def strictSupport {ι:Type*} (p:ι→P) : Prop :=
  Function.Injective p ∧ ∀ i, p i∉convexHull ℝ (p '' {j|j≠i})

def tangentGap (x:ℝ) (p:P) : ℝ := p.1+4*p.2-2*x*(p.1+2*p.2)+x^2
lemma tangentGap_parabola (x y:ℝ) : tangentGap x (parabola y)=(y-x)^2 := by
  simp [parabola,tangentGap];ring
lemma tangentGap_convex (x:ℝ) : Convex ℝ {p:P|0<tangentGap x p} := by
  intro p hp q hq a b ha hb hab
  change 0<tangentGap x p at hp
  change 0<tangentGap x q at hq
  change 0<tangentGap x (a • p+b • q)
  have he:tangentGap x (a • p+b • q)=a*tangentGap x p+b*tangentGap x q:=by
    simp [tangentGap]
    linear_combination -(x^2)*hab
  rw [he]
  have hcase:0<a∨0<b:=by by_contra! h;linarith
  rcases hcase with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos h hp) (mul_nonneg hb hq.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp.le) (mul_pos h hq)

lemma parabola_strict {ι:Type*} {r:ι→ℝ} (hr:Function.Injective r) :
    strictSupport (parabola∘r) := by
  refine ⟨parabola_injective.comp hr,?_⟩
  intro i hi
  have hsub : (parabola∘r) '' {j|j≠i}⊆{p:P|0<tangentGap (r i) p} := by
    rintro _ ⟨j,hj,rfl⟩
    change 0<tangentGap (r i) (parabola (r j))
    rw [tangentGap_parabola]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun he=>hj (hr he)))
  have H:=convexHull_min hsub (tangentGap_convex (r i)) hi
  change 0<tangentGap (r i) (parabola (r i)) at H
  rw [tangentGap_parabola,sub_self] at H
  norm_num at H

/-- Perturb three clusters of labelled points to distinct strictly convex vertices. -/
def cluster {n:ℕ} (r:Fin n→Fin 3) (ε:ℝ) (i:Fin n) : P :=
  parabola ((r i).val+ε*i.val)

lemma cluster_continuous {n:ℕ} (r:Fin n→Fin 3) (i:Fin n) : Continuous (fun ε=>cluster r ε i) := by
  unfold cluster
  exact parabola_continuous.comp (by fun_prop)

lemma cluster_strict {n:ℕ} (r:Fin n→Fin 3) {ε:ℝ} (hε:0<ε) (hεn:ε*n<1) :
    strictSupport (cluster r ε) := by
  apply parabola_strict
  intro i j he
  have hi:ε*i.val<1:=(mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) hε).trans hεn
  have hj:ε*j.val<1:=(mul_lt_mul_of_pos_left (by exact_mod_cast j.isLt) hε).trans hεn
  have hi0:0≤ε*i.val:=by positivity
  have hj0:0≤ε*j.val:=by positivity
  have hr:(r i).val=(r j).val:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hcast:((r i).val:ℝ)+1≤(r j).val:=by exact_mod_cast (show (r i).val+1≤(r j).val by omega)
      linarith
    · have hcast:((r j).val:ℝ)+1≤(r i).val:=by exact_mod_cast (show (r j).val+1≤(r i).val by omega)
      linarith
  have h1:((r i).val:ℝ)=((r j).val:ℝ):=by exact_mod_cast hr
  have h2:ε*(i.val:ℝ)=ε*(j.val:ℝ):=by linarith
  apply Fin.ext
  exact_mod_cast (mul_left_cancel₀ hε.ne' h2)

lemma cluster_zero {n:ℕ} (r:Fin n→Fin 3) (i:Fin n) : cluster r 0 i∈({B 0,A,C}:Set P) := by
  have H:cluster r 0 i=parabola (r i).val:=by simp [cluster]
  rw [H]
  rcases (show r i=0∨r i=1∨r i=2 by omega) with he|he|he
  · simp [he,parabola0]
  · simp [he,parabola1]
  · simp [he,parabola2]

lemma cluster_range_zero {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) :
    Set.range (cluster r 0)=({B 0,A,C}:Set P) := by
  apply le_antisymm
  · rintro p ⟨i,rfl⟩;exact cluster_zero r i
  · intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · obtain ⟨i,hi⟩:=hr 0
      exact ⟨i,by simp [cluster,hi,parabola0]⟩
    · obtain ⟨i,hi⟩:=hr 1
      exact ⟨i,by simp [cluster,hi,parabola1]⟩
    · obtain ⟨i,hi⟩:=hr 2
      exact ⟨i,by simp [cluster,hi,parabola2]⟩

lemma hullArea_mono_finite {S T:Set P} (hT:T.Finite) (h:S⊆T) : hullArea S≤hullArea T :=
  measureReal_mono (convexHull_mono h) (hT.isCompact_convexHull ℝ).measure_lt_top.ne

def expanded (δ:ℝ) : Set P := {(-δ,-δ),(1+3*δ,-δ),(-δ,1+3*δ)}

lemma expanded_finite (δ:ℝ) : (expanded δ).Finite:=by unfold expanded;exact ((finite_singleton _).insert _).insert _

lemma expanded_area (δ:ℝ) : hullArea (expanded δ)=(1+4*δ)^2/2 := by
  unfold expanded
  rw [triArea_eq]
  have he:orient (-δ,-δ) (1+3*δ,-δ) (-δ,1+3*δ)=(1+4*δ)^2 := by simp [orient,det];ring
  rw [triArea,he,abs_of_nonneg (sq_nonneg _)]

lemma mem_expanded_hull {δ:ℝ} (hδ:0≤δ) {p:P} (h1:-δ≤p.1) (h2:-δ≤p.2) (h3:p.1+p.2≤1+2*δ) :
    p∈convexHull ℝ (expanded δ) := by
  let d:=1+4*δ
  have hd:0<d:=by dsimp [d];linarith
  let q:P:=((p.1+δ)/d,(p.2+δ)/d)
  have hq:q∈baseTri:=by
    change 0≤(p.1+δ)/d ∧ 0≤(p.2+δ)/d ∧ (p.1+δ)/d+(p.2+δ)/d≤1
    refine ⟨div_nonneg (by linarith) hd.le,div_nonneg (by linarith) hd.le,?_⟩
    rw [←add_div,div_le_one hd];dsimp [d];linarith
  unfold expanded
  rw [←affineCols_hull]
  refine ⟨q,hq,?_⟩
  rw [affineCols_apply]
  ext <;> simp [q,d] <;> field_simp [show 1+4*δ≠0 by linarith] <;> ring

lemma near_base_in_expanded {δ:ℝ} (hδ:0≤δ) {p q:P} (hq:q∈({B 0,A,C}:Set P)) (h:‖p-q‖≤δ):
    p∈convexHull ℝ (expanded δ) := by
  rw [Prod.norm_def,max_le_iff] at h
  change |p.1-q.1|≤δ ∧ |p.2-q.2|≤δ at h
  have h1:=abs_le.mp h.1
  have h2:=abs_le.mp h.2
  simp only [mem_insert_iff,mem_singleton_iff] at hq
  apply mem_expanded_hull hδ
  all_goals rcases hq with rfl|rfl|rfl <;> norm_num [A,C,B] at h1 h2 ⊢ <;> linarith

lemma triangle_near_upper {ι:Type*} [Finite ι] {p q:ι→P} {δ:ℝ} (hδ:0≤δ)
    (hq:∀ i,q i∈({B 0,A,C}:Set P)) (h:∀ i,‖p i-q i‖≤δ) :
    hullArea (Set.range p)≤(1+4*δ)^2/2 := by
  have hsub:Set.range p⊆convexHull ℝ (expanded δ):=by
    rintro _ ⟨i,rfl⟩
    exact near_base_in_expanded hδ (hq i) (h i)
  have hconv:=convexHull_min hsub (convex_convexHull ℝ (expanded δ))
  unfold hullArea
  refine (measureReal_mono hconv ((expanded_finite δ).isCompact_convexHull ℝ).measure_lt_top.ne).trans_eq ?_
  exact expanded_area δ

lemma triArea_cont {T:Type*} [TopologicalSpace T] {a b c:T→P}
    (ha:Continuous a) (hb:Continuous b) (hc:Continuous c) :
    Continuous (fun t=>triArea (a t) (b t) (c t)) := by
  unfold triArea orient det
  fun_prop

theorem cluster_hull_tendsto {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) :
    Tendsto (fun ε:ℝ=>hullArea (Set.range (cluster r ε))) (𝓝 0) (𝓝 (1/2)) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨i,hi⟩:=hr 0
    obtain ⟨j,hj⟩:=hr 1
    obtain ⟨k,hk⟩:=hr 2
    have H:=triArea_cont (cluster_continuous r i) (cluster_continuous r j) (cluster_continuous r k)
    have h0:triArea (cluster r 0 i) (cluster r 0 j) (cluster r 0 k)=1/2:=by
      simp [cluster,hi,hj,hk,parabola0,parabola1,parabola2,←triArea_eq,ear_area]
    have ht:=H.continuousAt.eventually (lt_mem_nhds (show z<triArea (cluster r 0 i) (cluster r 0 j) (cluster r 0 k) by rwa [h0]))
    filter_upwards [ht] with ε hε
    refine hε.trans_le ?_
    rw [←triArea_eq]
    apply hullArea_mono_finite (Set.finite_range _)
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
    · exact ⟨k,rfl⟩
  · intro z hz
    let δ:=min 1 ((z-1/2)/24)
    have hδ:0<δ:=lt_min zero_lt_one (by linarith)
    have hδ1:δ≤1:=min_le_left _ _
    have hδ2:δ≤(z-1/2)/24:=min_le_right _ _
    have hsmall:(1+4*δ)^2/2<z:=by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have he:∀i:Fin n,∀ᶠ ε:ℝ in 𝓝 0, ‖cluster r ε i-cluster r 0 i‖≤δ:=by
      intro i
      have H:Continuous (fun ε:ℝ=>‖cluster r ε i-cluster r 0 i‖):=((cluster_continuous r i).sub continuous_const).norm
      have ht:=H.continuousAt.eventually (gt_mem_nhds (show ‖cluster r 0 i-cluster r 0 i‖<δ by simpa using hδ))
      exact ht.mono (fun _ h=>h.le)
    filter_upwards [Filter.eventually_all.mpr he] with ε hε
    exact (triangle_near_upper hδ.le (cluster_zero r) hε).trans_lt hsmall

#print axioms cluster_strict
#print axioms cluster_hull_tendsto
end Radnaasumberel
