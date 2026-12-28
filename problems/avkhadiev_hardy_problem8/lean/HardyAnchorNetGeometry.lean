module
public import problems.avkhadiev_hardy_problem8.lean.HardyAnchorGeometry

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric Filter Topology
open HardyObstacleDetour HardyPeriodicAttractor HardyIFSAttractor HardyRetainedPrisms HardyAnchorGeometry
namespace HardyAnchorNetGeometry
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def θ : ℝ := (2:ℝ)^(-30:ℤ)
def ℓ : ℝ := a^2
def σ : ℝ := γ*ℓ/16
def δ : ℝ := γ/16
def θe : V := ![0,0,θ]
abbrev E : Set V := box (expandLo rootLo δ) (expandHi rootHi δ)

theorem θ_pos : 0 < θ := by unfold θ; positivity
theorem ell_pos : 0 < ℓ := by unfold ℓ; exact pow_pos a_pos _
theorem sigma_pos : 0 < σ := by unfold σ; exact div_pos (mul_pos gamma_pos ell_pos) (by norm_num)
theorem delta_pos : 0 < δ := by unfold δ; exact div_pos gamma_pos (by norm_num)

theorem scale_constants :
    σ = ℓ*δ ∧ 4*ℓ < θ*a ∧ 2*σ < θ ∧ σ < 2*γ-θ ∧
      4*σ < 2*γ*ℓ ∧ 4*ℓ < θ := by
  unfold σ ℓ δ θ a γ
  norm_num

/-- Coordinate-to-Euclidean inverse is continuous by the exact norm comparison. -/
theorem ofLp_continuous : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → V) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  have hh := (euclideanDist_sup_comparison (WithLp.ofLp x) (WithLp.ofLp y)).1
  rw [euclideanDist_eq_PiL2,WithLp.toLp_ofLp,WithLp.toLp_ofLp] at hh
  simpa using hh

theorem C_closed (hne : Nonempty J) : IsClosed C := by
  exact (literal_retained_domain hne).2.2.1

theorem liftC_closed (hne : Nonempty J) : IsClosed (lift C) := by
  rw [lift_eq_preimage]
  exact (C_closed hne).preimage ofLp_continuous

theorem actual_d_positive (hne : Nonempty J) {x : V} (hx : x ∈ Cᶜ) : 0 < dE x C := by
  have hl : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) ∉ lift C := by
    rw [lift_eq_preimage]
    exact hx
  have hne' := (C_nonempty hne).image (WithLp.toLp 2)
  have hc := (liftC_closed hne).mem_iff_infDist_zero (x := WithLp.toLp 2 x) hne'
  exact lt_of_le_of_ne infDist_nonneg (Ne.symm (fun h => hl (hc.mpr h)))

theorem nearest_actual_complement (hne : Nonempty J) (x : V) :
    ∃ y ∈ C, dE x C = euclideanDist x y := by
  obtain ⟨y,hy,hd⟩ := (liftC_closed hne).exists_infDist_eq_dist
    ((C_nonempty hne).image (WithLp.toLp 2)) (WithLp.toLp 2 x)
  obtain ⟨y,hy,rfl⟩ := hy
  exact ⟨y,hy,hd.trans (euclideanDist_eq_PiL2 x y).symm⟩

/-- Exact choice of generation in the consecutive multiplicative intervals.
The least m with theta*lambda^m <= d is at least one, so n=m-1. -/
theorem choose_level {d : ℝ} (hd : 0 < d) (hdθ : d < θ) :
    ∃ n : ℕ, θ*a ≤ d/a^n ∧ d/a^n < θ := by
  have ha1 : a < 1 := by unfold a; norm_num
  have hT : Tendsto (fun n : ℕ => θ*a^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one a_pos.le ha1).const_mul θ
  have hex : ∃ n : ℕ, θ*a^n ≤ d := by
    obtain ⟨n,hn⟩ := (hT.eventually (gt_mem_nhds hd)).exists
    exact ⟨n,hn.le⟩
  let k := Nat.find hex
  have hk : θ*a^k ≤ d := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at hk
    exact (not_le_of_gt hdθ) hk
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hmin : d < θ*a^n := by
    have hh : n < k := by omega
    exact lt_of_not_ge (Nat.find_min hex hh)
  refine ⟨n,(le_div_iff₀ (pow_pos a_pos _)).mpr ?_, (div_lt_iff₀ (pow_pos a_pos _)).mpr (by simpa [mul_comm] using hmin)⟩
  rw [hn,pow_succ] at hk
  simpa [mul_assoc,mul_comm,mul_left_comm] using hk

/-- Uniform minimum separation of every unequal equal-length level prism;
the first differing child and the common-prefix Euclidean scale suffice. -/
theorem same_level_gap (w v : List J) (hlen : w.length = v.length) (hne : w ≠ v)
    (x y : V) (hx : x ∈ P) (hy : y ∈ P) :
    2*γ*a^w.length ≤ euclideanDist (W w x) (W v y) := by
  obtain ⟨p,u,t,i,j,hw,hv,hij,ht⟩ := first_divergence w v hlen hne
  rw [hw,hv,W_append,W_append,W_similarity]
  change 2*γ*a^(p++i::u).length ≤ a^p.length * euclideanDist (S i (W u x)) (S j (W t y))
  have hg := child_gap hij (W_into u x hx) (W_into t y hy)
  have ha : a^(p++i::u).length ≤ a^(p.length+1) := by
    apply pow_le_pow_of_le_one a_pos.le a_le_one
    simp
  calc
    _ ≤ 2*γ*a^(p.length+1) := mul_le_mul_of_nonneg_left ha (by linarith [gamma_pos])
    _ = a^p.length*(2*γ*a) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (pow_nonneg a_pos.le _)

theorem normalized_level_gap (w v : List J) (hlen : w.length = v.length) (hne : w ≠ v)
    (x y : V) (hx : x ∈ P) (hy : y ∈ P) :
    2*γ ≤ euclideanDist x ((W w).symm (W v y)) := by
  have hg := same_level_gap w v hlen hne x y hx hy
  have he : W w ((W w).symm (W v y)) = W v y := (W _).apply_symm_apply _
  rw [← he,W_similarity] at hg
  exact le_of_mul_le_mul_left (by nlinarith [hg] : a^w.length*(2*γ) ≤
    a^w.length*euclideanDist x ((W w).symm (W v y))) (pow_pos a_pos _)

/-- Normalized distance to all other generation prisms is at least 2 gamma
from every point of the root prism; across different periods it is even
larger, at least (T-4)/a^n. -/
theorem normalized_other_period_gap (z z' : Z) (hne : z ≠ z') (w v : List J)
    (x y : V) (hx : x ∈ P) (hy : y ∈ P) :
    T-4 ≤ euclideanDist x ((G z w).symm (G z' v y)) := by
  let X := G z w x
  let Y := G z' v y
  let u := (G z w).symm Y
  have he : G z w u = Y := (G _ _).apply_symm_apply _
  have h1 : euclideanDist X (center T z) ≤ 2 := by
    change euclideanDist (center T z+W w x) (center T z) ≤ 2
    calc
      _ = euclideanDist (center T z+W w x) (center T z+0) := by simp
      _ = euclideanDist (W w x) 0 := euclidean_translate _ _ _
      _ ≤ _ := root_euclidean_radius _ (W_into w x hx)
  have h2 : euclideanDist Y (center T z') ≤ 2 := by
    change euclideanDist (center T z'+W v y) (center T z') ≤ 2
    calc
      _ = euclideanDist (center T z'+W v y) (center T z'+0) := by simp
      _ = euclideanDist (W v y) 0 := euclidean_translate _ _ _
      _ ≤ _ := root_euclidean_radius _ (W_into v y hy)
  have h3 := euclidean_triangle (center T z) X (center T z')
  rw [euclidean_symm (center T z) X] at h3
  have h4 := euclidean_triangle X Y (center T z')
  have hp := (centers_separated T_pos hne).trans (euclideanDist_sup_comparison _ _).1
  have hgap : T-4 ≤ euclideanDist X Y := by linarith
  change T-4 ≤ euclideanDist x u
  have he' : euclideanDist X Y = a^w.length*euclideanDist x u := by
    change euclideanDist (G z w x) Y = _
    rw [← he,G_similarity]
  rw [he'] at hgap
  have hfac : a^w.length ≤ 1 := pow_le_one₀ a_pos.le a_le_one
  have hmul := mul_le_mul_of_nonneg_right hfac (euclidean_nonneg x u)
  exact hgap.trans (by simpa using hmul)

/-- The selected closest point belongs to an actual generation word. The
normalized point is within theta of that prism and has actual clearance
ratio in [theta lambda, theta). -/
theorem near_complement_normalization (hne : Nonempty J) {x : V}
    (hx : x ∈ Cᶜ) (hnear : dE x C < θ) :
    ∃ (z : Z) (w : List J) (f : V),
      f ∈ F ∧ dE x C = euclideanDist x (G z w f) ∧
      θ*a ≤ dE x C/a^w.length ∧ dE x C/a^w.length < θ ∧
      euclideanDist ((G z w).symm x) f = dE x C/a^w.length := by
  obtain ⟨n,hnlo,hnhi⟩ := choose_level (actual_d_positive hne hx) hnear
  obtain ⟨y,hy,hd⟩ := nearest_actual_complement hne x
  obtain ⟨z,f,hf,he⟩ := mem_iUnion.mp hy
  obtain ⟨w,u,hw,hu,he2⟩ := F_word_cover n hf
  have hy' : G z w u = y := by rw [G_apply,he2]; exact he
  refine ⟨z,w,u,hu,by rw [hy']; exact hd,by rwa [hw],by rwa [hw],?_⟩
  have hdist : euclideanDist x (G z w u) =
      a^w.length*euclideanDist ((G z w).symm x) u := by
    calc
      _ = euclideanDist (G z w ((G z w).symm x)) (G z w u) := congrArg (fun y => euclideanDist y (G z w u)) ((G z w).apply_symm_apply x).symm
      _ = _ := G_similarity _ _ _ _
  rw [hy',← hd] at hdist
  exact (eq_div_iff (pow_pos a_pos _).ne').mpr (by nlinarith [hdist])

/-- Every point of an expanded depth-two box is within 2 sigma of its
original prism. The factor 2 uses d_2 <= 2 d_sup, sufficient for packing. -/
theorem expanded_depth_two_near {w : List J} (hw : w.length=2) {y : V}
    (hy : y ∈ W w '' E) :
    ∃ x ∈ W w '' P, euclideanDist y x ≤ 2*σ := by
  obtain ⟨v,hv,rfl⟩ := hy
  have hbounds : ∀ j, rootLo j ≤ rootHi j := by intro j; fin_cases j <;> norm_num [rootLo,rootHi]
  obtain ⟨u,hu,hdu⟩ := expanded_box_near hbounds delta_pos.le hv
  refine ⟨W w u,mem_image_of_mem _ hu,?_⟩
  rw [W_similarity,hw]
  have hnorm := (euclideanDist_sup_comparison v u).2.trans (mul_le_mul_of_nonneg_left hdu (by norm_num))
  calc
    _ ≤ a^2*(2*δ) := mul_le_mul_of_nonneg_left hnorm (pow_nonneg a_pos.le _)
    _ = _ := by unfold σ ℓ δ; ring

/-- Every expanded depth-two box meets its own descendant attractor at
distance less than 4 ell from each point of the expanded box. -/
theorem expanded_depth_two_near_F (hne : Nonempty J) {w : List J}
    (hw : w.length=2) {y : V} (hy : y ∈ W w '' E) :
    ∃ f ∈ F, euclideanDist y f < 4*ℓ := by
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨u,hu⟩ := F_nonempty hne
  have huP := F_subset_P hu
  refine ⟨W w u,F_word_image_subset w (mem_image_of_mem _ hu),?_⟩
  rw [W_similarity,hw]
  have hbounds : ∀ j, rootLo j ≤ rootHi j := by intro j; fin_cases j <;> norm_num [rootLo,rootHi]
  obtain ⟨q,hq,hdq⟩ := expanded_box_near hbounds delta_pos.le hv
  -- Euclidean diameter of the original 2x2x1 box is <=3.
  have hdiam : euclideanDist q u ≤ 3 := by
    have hq' := root_coordinates q hq
    have hu' := root_coordinates u huP
    have h0 := abs_le.mp hq'.1
    have h1 := abs_le.mp hq'.2.1
    have h2 := hq'.2.2
    have g0 := abs_le.mp hu'.1
    have g1 := abs_le.mp hu'.2.1
    have g2 := hu'.2.2
    have d0 : |q 0-u 0| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have d1 : |q 1-u 1| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have d2 : |q 2-u 2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have he := euclidean_sq q u
    rw [Fin.sum_univ_three] at he
    nlinarith [sq_abs (q 0-u 0),sq_abs (q 1-u 1),sq_abs (q 2-u 2),
      abs_nonneg (q 0-u 0),abs_nonneg (q 1-u 1),abs_nonneg (q 2-u 2),euclidean_nonneg q u]
  have hh := euclidean_triangle v q u
  have hdv := (euclideanDist_sup_comparison v q).2.trans (mul_le_mul_of_nonneg_left hdq (by norm_num))
  have hδ : 2*δ < 1 := by unfold δ γ; norm_num
  have hlt : euclideanDist v u < 4 := by linarith
  have hh' := mul_lt_mul_of_pos_left hlt (pow_pos a_pos 2)
  unfold ℓ
  linarith

/-- No normalized near-point can lie in any depth-two enlarged prism:
such membership would give a descendant within 4 ell, contradicting
the lower selected scale theta*lambda. -/
theorem near_point_outside_expanded (hne : Nonempty J) (z : Z) (w : List J)
    (x : V) (hlevel : θ*a ≤ dE x C/a^w.length)
    (v : List J) (hv : v.length=2) : (G z w).symm x ∉ W v '' E := by
  intro h
  obtain ⟨f,hf,hd⟩ := expanded_depth_two_near_F hne hv h
  have hf' : G z w f ∈ C := by
    exact mem_iUnion.mpr ⟨z,W w f,F_word_image_subset w (mem_image_of_mem _ hf),rfl⟩
  have hbound := dE_le_dist (x := x) hf'
  have he : euclideanDist x (G z w f) =
      a^w.length*euclideanDist ((G z w).symm x) f := by
    calc
      _ = euclideanDist (G z w ((G z w).symm x)) (G z w f) :=
        congrArg (fun y => euclideanDist y (G z w f)) ((G z w).apply_symm_apply x).symm
      _ = _ := G_similarity _ _ _ _
  rw [he] at hbound
  have hratio : dE x C/a^w.length ≤ euclideanDist ((G z w).symm x) f :=
    (div_le_iff₀ (pow_pos a_pos _)).mpr (by nlinarith [hbound])
  linarith [scale_constants.2.1]

/-- Every point outside an enlarged box is at Euclidean distance >= sigma
from the actual unenlarged depth-two prism. -/
theorem outside_expanded_clearance {w : List J} (hw : w.length=2) {y x : V}
    (hy : y ∉ W w '' E) (hx : x ∈ W w '' P) : σ ≤ euclideanDist y x := by
  obtain ⟨u,hu,rfl⟩ := hx
  let v := (W w).symm y
  have he : W w v = y := (W _).apply_symm_apply _
  have hv : v ∉ E := fun h => hy ⟨v,h,he⟩
  have hd : δ ≤ euclideanDist v u := by
    by_contra! h
    exact hv (near_box_in_expanded hu (h.le.trans' (euclideanDist_sup_comparison v u).1))
  have hs : ℓ*δ ≤ ℓ*euclideanDist v u := mul_le_mul_of_nonneg_left hd ell_pos.le
  rw [← scale_constants.1] at hs
  rw [← he,W_similarity,hw]
  exact hs

/-- All expanded depth-two boxes are pairwise disjoint, since original
level-two prism separation is >=2 gamma ell and total enlargement <=4 sigma. -/
theorem expanded_depth_two_disjoint {w v : List J} (hw : w.length=2)
    (hv : v.length=2) (hne : w ≠ v) : Disjoint (W w '' E) (W v '' E) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,hxD⟩ := expanded_depth_two_near hw hz
  obtain ⟨y,hy,hyD⟩ := expanded_depth_two_near hv hz'
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  have hgap := same_level_gap w v (hw.trans hv.symm) hne p q hp hq
  rw [hw] at hgap
  have htri := euclidean_triangle (W w p) z (W v q)
  rw [euclidean_symm (W w p) z] at htri
  have hσ := scale_constants.2.2.2.2.1
  unfold ℓ at hσ
  linarith

theorem θe_norm : euclideanDist θe 0 = θ := by
  unfold euclideanDist
  rw [Fin.sum_univ_three]
  change Real.sqrt (((0:ℝ)-0)^2+(0-0)^2+(θ-0)^2) = θ
  simp only [sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Real.sqrt_sq θ_pos.le]

/-- The target at height theta is outside every enlarged depth-two prism
because all original prisms are below the plane and enlargement < theta. -/
theorem theta_endpoint_outside_expanded {w : List J} (hw : w.length=2) :
    θe ∉ W w '' E := by
  intro h
  obtain ⟨x,hx,hd⟩ := expanded_depth_two_near hw h
  obtain ⟨u,hu,rfl⟩ := hx
  have hz := (root_coordinates (W w u) (W_into w u hu)).2.2.2
  have hcoord := euclidean_coord θe (W w u) 2
  change |θ-W w u 2| ≤ _ at hcoord
  rw [abs_of_nonneg (by linarith [θ_pos] : 0 ≤ θ-W w u 2)] at hcoord
  linarith [scale_constants.2.2.1]

/-- Point within theta of the current normalized root lies at least
2 gamma-theta away from any other same-generation root, and even farther
from every different-period root. This is the clearance needed for local
detours confined to the theta-neighborhood of P. -/
theorem near_P_remote_clearance (z z' : Z) (w v : List J)
    (hlen : w.length=v.length) (hneq : z ≠ z' ∨ w ≠ v)
    {x p y : V} (hp : p ∈ P) (hy : y ∈ P) (hnear : euclideanDist x p ≤ θ) :
    2*γ-θ ≤ euclideanDist x ((G z w).symm (G z' v y)) := by
  let u := (G z w).symm (G z' v y)
  have hsep : 2*γ ≤ euclideanDist p u := by
    by_cases hz : z=z'
    · subst z'
      have hw : w ≠ v := hneq.resolve_left (by simp)
      have hh := normalized_level_gap w v hlen hw p y hp hy
      change 2*γ ≤ euclideanDist p ((G z w).symm (center T z+W v y))
      rw [G_inverse_same_period]
      exact hh
    · have hh := normalized_other_period_gap z z' hz w v p y hp hy
      exact (show 2*γ ≤ T-4 by unfold γ T; norm_num).trans hh
  have htri := euclidean_triangle p x u
  rw [euclidean_symm p x] at htri
  linarith

/-- A detour point in the theta-neighborhood of P that avoids all enlarged
depth-two box interiors stays at least sigma from every complementary
attractor point, including all external sibling/period copies. -/
theorem local_detour_clearance (hne : Nonempty J) (z : Z) (w : List J)
    (x p : V) (hp : p ∈ P) (hnear : euclideanDist x p ≤ θ)
    (hout : ∀ v : List J, v.length=2 → x ∉ interior (W v '' E)) :
    a^w.length*σ ≤ dE (G z w x) C := by
  apply dE_lower (C_nonempty hne)
  intro y hy
  obtain ⟨z',f,hf,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨v,u,hv,hu,he⟩ := F_word_cover w.length hf
  let q := (G z w).symm (G z' v u)
  have hGq : G z w q = G z' v u := (G _ _).apply_symm_apply _
  have heG : G z' v u = center T z'+f := by rw [G_apply,he]
  change a^w.length*σ ≤ euclideanDist (G z w x) (center T z'+f)
  rw [← heG,← hGq,G_similarity]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a_pos.le _)
  by_cases hz : z=z'
  · subst z'
    by_cases hw : w=v
    · subst v
      have hqu : q=u := by change (G z w).symm (G z w u)=u; exact (G z w).symm_apply_apply _
      rw [hqu]
      obtain ⟨t,t0,ht,htF,hte⟩ := F_word_cover 2 hu
      -- Need only avoidance of interiors, not the closed enlarged boxes.
      have hnot := hout t ht
      have hnot' : (W t).symm x ∉ interior E := by
        intro h
        apply hnot
        rw [← (show W t '' interior E = interior (W t '' E) from (W t).toHomeomorph.image_interior E)]
        exact ⟨(W t).symm x,h,(W t).apply_symm_apply x⟩
      have hdelta : δ ≤ euclideanDist ((W t).symm x) t0 := by
        by_contra! h
        have hsup := (euclideanDist_sup_comparison ((W t).symm x) t0).1.trans_lt h
        have htP := F_subset_P htF
        apply hnot'
        rw [box_interior]
        apply Set.mem_pi.mpr
        intro j _
        have hj := (dist_le_pi_dist ((W t).symm x) t0 j).trans_lt hsup
        rw [Real.dist_eq,abs_lt] at hj
        have hb := mem_box.mp htP j
        change rootLo j-δ < (W t).symm x j ∧ (W t).symm x j < rootHi j+δ
        constructor <;> linarith [hj.1,hj.2,hb.1,hb.2]
      have hbound : δ*ℓ ≤ euclideanDist x u := by
        rw [← hte]
        calc
          _ ≤ ℓ*euclideanDist ((W t).symm x) t0 := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hdelta ell_pos.le
          _ = euclideanDist x (W t t0) := by
            unfold ℓ
            rw [← ht,← W_similarity t ((W t).symm x) t0,(W t).apply_symm_apply]
      simpa [scale_constants.1,mul_comm] using hbound
    · exact scale_constants.2.2.2.1.le.trans (near_P_remote_clearance z z w v hv.symm (Or.inr hw) hp (F_subset_P hu) hnear)
  · exact scale_constants.2.2.2.1.le.trans (near_P_remote_clearance z z' w v hv.symm (Or.inl hz) hp (F_subset_P hu) hnear)

/-- A nearest grid center by rounding each coordinate, within Euclidean
distance T from any point; the far-case initial segment to theta e3 is
therefore shorter than 2^24. -/
theorem nearest_grid_segment (x : V) :
    ∃ z : Z, euclideanDist x (center T z+θe) ≤ 2^24 := by
  let z : Z := fun j => ⌊x j/T+1/2⌋
  have hc : dist x (center T z) ≤ T/2 := by
    apply (dist_pi_le_iff (by linarith [T_pos] : 0 ≤ T/2)).mpr
    intro j
    rw [Real.dist_eq]
    change |x j - T*(⌊x j/T+1/2⌋:ℤ)| ≤ T/2
    have h1 := Int.floor_le (x j/T+1/2)
    have h2 := Int.lt_floor_add_one (x j/T+1/2)
    have hT1 := mul_le_mul_of_nonneg_left h1 T_pos.le
    have hT2 := mul_lt_mul_of_pos_left h2 T_pos
    have heq : T*(x j/T+1/2) = x j+T/2 := by field_simp [T_pos.ne']
    rw [heq] at hT1 hT2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd : euclideanDist x (center T z) ≤ T := by
    have hh := (euclideanDist_sup_comparison x (center T z)).2
    linarith
  refine ⟨z,?_⟩
  have hh := euclidean_triangle x (center T z) (center T z+θe)
  have hθ : euclideanDist (center T z) (center T z+θe)=θ := by
    calc
      _ = euclideanDist (center T z+0) (center T z+θe) := by simp
      _ = euclideanDist 0 θe := euclidean_translate _ _ _
      _ = θ := by rw [euclidean_symm,θe_norm]
  rw [hθ] at hh
  have hT : T+θ ≤ (2:ℝ)^24 := by unfold T θ; norm_num
  linarith

/-- Far-away points, with actual clearance >=theta, avoid every periodic
enlarged depth-two prism. -/
theorem far_point_outside_expanded (hne : Nonempty J) {x : V} (hfar : θ ≤ dE x C)
    (z : Z) {v : List J} (hv : v.length=2) :
    x ∉ (fun q : V => center T z+q) '' (W v '' E) := by
  rintro ⟨u,hu,rfl⟩
  obtain ⟨f,hf,hdf⟩ := expanded_depth_two_near_F hne hv hu
  have hf' : center T z+f ∈ C := mem_iUnion.mpr ⟨z,f,hf,rfl⟩
  have hbound := dE_le_dist (x := center T z+u) hf'
  rw [euclidean_translate] at hbound
  linarith [scale_constants.2.2.2.2.2]

/-- Euclidean distance across the closed root box has exact diameter <=3. -/
theorem root_diameter {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    euclideanDist p q ≤ 3 := by
  obtain ⟨hp0,hp1,hp2,hp3⟩ := root_coordinates p hp
  obtain ⟨hq0,hq1,hq2,hq3⟩ := root_coordinates q hq
  have hp0' := abs_le.mp hp0
  have hp1' := abs_le.mp hp1
  have hq0' := abs_le.mp hq0
  have hq1' := abs_le.mp hq1
  have d0 : |p 0-q 0| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have d1 : |p 1-q 1| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have d2 : |p 2-q 2| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he := euclidean_sq p q
  rw [Fin.sum_univ_three] at he
  nlinarith [sq_abs (p 0-q 0),sq_abs (p 1-q 1),sq_abs (p 2-q 2),
    abs_nonneg (p 0-q 0),abs_nonneg (p 1-q 1),abs_nonneg (p 2-q 2),euclidean_nonneg p q]

theorem expanded_depth_two_diameter {w : List J} (hw : w.length=2) {x y : V}
    (hx : x ∈ W w '' E) (hy : y ∈ W w '' E) :
    euclideanDist x y ≤ 4*ℓ := by
  obtain ⟨p,hp,hpd⟩ := expanded_depth_two_near hw hx
  obtain ⟨q,hq,hqd⟩ := expanded_depth_two_near hw hy
  obtain ⟨u,hu,rfl⟩ := hp
  obtain ⟨v,hv,rfl⟩ := hq
  have hdiam := root_diameter hu hv
  have hW : euclideanDist (W w u) (W w v) ≤ 3*ℓ := by
    rw [W_similarity,hw]
    unfold ℓ
    nlinarith [mul_le_mul_of_nonneg_left hdiam (pow_nonneg a_pos.le 2)]
  have htri1 := euclidean_triangle x (W w u) y
  have htri2 := euclidean_triangle (W w u) (W w v) y
  rw [euclidean_symm (W w v) y] at htri2
  have hσ : 4*σ ≤ ℓ := by unfold σ γ; nlinarith [ell_pos]
  linarith

/-- Distances from exterior points of the enlarged *interior* to an original
depth-two prism are at least sigma, including points lying on the boundary. -/
theorem outside_interior_expanded_clearance {w : List J} (hw : w.length=2)
    {x y : V} (hx : x ∉ interior (W w '' E)) (hy : y ∈ W w '' P) :
    σ ≤ euclideanDist x y := by
  obtain ⟨u,hu,rfl⟩ := hy
  let v := (W w).symm x
  have he : W w v = x := (W _).apply_symm_apply _
  have hv : v ∉ interior E := by
    intro h
    apply hx
    rw [← (show W w '' interior E = interior (W w '' E) from (W w).toHomeomorph.image_interior E)]
    exact ⟨v,h,he⟩
  have hd : δ ≤ euclideanDist v u := by
    by_contra! h
    have hsup := (euclideanDist_sup_comparison v u).1.trans_lt h
    apply hv
    rw [box_interior]
    apply Set.mem_pi.mpr
    intro j _
    have hj := (dist_le_pi_dist v u j).trans_lt hsup
    rw [Real.dist_eq,abs_lt] at hj
    have hb := mem_box.mp hu j
    change rootLo j-δ < v j ∧ v j < rootHi j+δ
    constructor <;> linarith [hj.1,hj.2,hb.1,hb.2]
  have hs : ℓ*δ ≤ ℓ*euclideanDist v u := mul_le_mul_of_nonneg_left hd ell_pos.le
  rw [← scale_constants.1] at hs
  rw [← he,W_similarity,hw]
  exact hs

/-- Convex Euclidean theta-neighborhood of the normalized root. This is
the buffer containing the local detour, not a larger arbitrary ball. -/
def nearRoot : Set V := {x | ∃ p ∈ P, euclideanDist x p ≤ θ}

theorem nearRoot_convex : Convex ℝ nearRoot := by
  intro x hx y hy a0 b0 ha hb hab
  obtain ⟨p,hp,hdp⟩ := hx
  obtain ⟨q,hq,hdq⟩ := hy
  refine ⟨a0 • p+b0 • q,(box_convex rootLo rootHi) hp hq ha hb hab,?_⟩
  rw [euclideanDist_eq_PiL2] at hdp hdq ⊢
  let X := (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
  let Y := (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))
  let P0 := (WithLp.toLp 2 p : EuclideanSpace ℝ (Fin 3))
  let Q0 := (WithLp.toLp 2 q : EuclideanSpace ℝ (Fin 3))
  change dist (a0 • X+b0 • Y) (a0 • P0+b0 • Q0) ≤ θ
  rw [dist_eq_norm]
  have he : a0 • X+b0 • Y-(a0 • P0+b0 • Q0) = a0 • (X-P0)+b0 • (Y-Q0) := by
    module
  rw [he]
  have hdp' : ‖X-P0‖ ≤ θ := by rw [← dist_eq_norm]; exact hdp
  have hdq' : ‖Y-Q0‖ ≤ θ := by rw [← dist_eq_norm]; exact hdq
  calc
    _ ≤ ‖a0 • (X-P0)‖+‖b0 • (Y-Q0)‖ := norm_add_le _ _
    _ = a0*‖X-P0‖+b0*‖Y-Q0‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a0*θ+b0*θ := add_le_add (mul_le_mul_of_nonneg_left hdp' ha) (mul_le_mul_of_nonneg_left hdq' hb)
    _ = θ := by rw [← add_mul,hab,one_mul]

theorem theta_mem_nearRoot : θe ∈ nearRoot := ⟨0,zero_mem_P,θe_norm.le⟩

theorem expanded_depth_two_in_nearRoot {w : List J} (hw : w.length=2) :
    W w '' E ⊆ nearRoot := by
  intro x hx
  obtain ⟨p,hp,hd⟩ := expanded_depth_two_near hw hx
  obtain ⟨q,hq,rfl⟩ := hp
  exact ⟨W w q,W_into w q hq,hd.trans scale_constants.2.2.1.le⟩

theorem nearRoot_segment_bound {x : V} (hx : x ∈ nearRoot) :
    euclideanDist x θe ≤ 2^24 := by
  obtain ⟨p,hp,hd⟩ := hx
  have hp0 := root_euclidean_radius p hp
  have ht1 := euclidean_triangle x p θe
  have ht2 := euclidean_triangle p 0 θe
  rw [euclidean_symm 0 θe,θe_norm] at ht2
  have hθ : 2+2*θ ≤ (2:ℝ)^24 := by unfold θ; norm_num
  linarith

abbrev TwoWords := Words J 2
abbrev PeriodIndex := Z × TwoWords

def periodicExpanded (k : PeriodIndex) : Set V :=
  translated T (W k.2.val '' E) k.1

def periodicOriginal (k : PeriodIndex) : Set V :=
  translated T (W k.2.val '' P) k.1

theorem expanded_radius {w : List J} (hw : w.length=2) :
    W w '' E ⊆ closedBall 0 3 := by
  intro x hx
  obtain ⟨p,hp,hd⟩ := expanded_depth_two_near hw hx
  obtain ⟨q,hq,rfl⟩ := hp
  have hq0 := root_euclidean_radius (W w q) (W_into w q hq)
  have ht := euclidean_triangle x (W w q) 0
  have hs : 2*σ ≤ 1 := by unfold σ ℓ a γ; norm_num
  exact (euclideanDist_sup_comparison x 0).1.trans (by linarith)

theorem periodic_expanded_locallyFinite : LocallyFinite periodicExpanded := by
  let _ : Finite J := sites_finite
  let _ : Finite TwoWords := finite_words J 2
  intro x
  obtain ⟨U,hU,hfin⟩ := locallyFinite_translated T_pos (isBounded_closedBall (x := (0:V)) (r := 3)) x
  refine ⟨U,hU,(hfin.prod (Set.finite_univ : (univ : Set TwoWords).Finite)).subset ?_⟩
  intro k hk
  exact ⟨hk.mono (inter_subset_inter (image_mono (expanded_radius k.2.property)) Subset.rfl),mem_univ _⟩

theorem periodic_expanded_disjoint (k l : PeriodIndex) (hne : k ≠ l) :
    Disjoint (periodicExpanded k) (periodicExpanded l) := by
  by_cases hz : k.1=l.1
  · have hw : k.2.val ≠ l.2.val := fun h => hne (Prod.ext hz (Subtype.ext h))
    have hd := expanded_depth_two_disjoint k.2.property l.2.property hw
    apply Set.disjoint_left.mpr
    rintro x ⟨p,hp,he⟩ ⟨q,hq,he'⟩
    change center T k.1+p=x at he
    change center T l.1+q=x at he'
    rw [← hz] at he'
    have h : p=q := add_left_cancel (he.trans he'.symm)
    exact Set.disjoint_left.mp hd hp (h.symm ▸ hq)
  · have hdiam : ∀ p ∈ closedBall (0:V) 3, ∀ q ∈ closedBall (0:V) 3, dist p q < T := by
      intro p hp q hq
      have ht := dist_triangle p 0 q
      rw [dist_comm 0 q] at ht
      have h1 : dist p 0 ≤ 3 := hp
      have h2 : dist q 0 ≤ 3 := hq
      have hT : 6 < T := by unfold T; norm_num
      linarith
    exact (translates_disjoint T_pos hdiam hz).mono
      (image_mono (expanded_radius k.2.property)) (image_mono (expanded_radius l.2.property))

theorem global_theta_endpoint_outside (z : Z) (k : PeriodIndex) :
    center T z+θe ∉ periodicExpanded k := by
  rintro ⟨u,hu,he⟩
  change center T k.1+u = center T z+θe at he
  by_cases hz : k.1=z
  · rw [hz] at he
    have hh := add_left_cancel he
    exact theta_endpoint_outside_expanded k.2.property (hh ▸ hu)
  · have hc := centers_separated T_pos hz
    have hd := expanded_radius k.2.property hu
    have h1 : dist (center T k.1) (center T z+θe) ≤ 3 := by
      rw [← he]
      calc
        _ = dist (center T k.1+0) (center T k.1+u) := by simp
        _ = dist 0 u := dist_add_left _ _ _
        _ ≤ _ := by rw [dist_comm]; exact hd
    have h2 : dist (center T z+θe) (center T z) ≤ θ := by
      calc
        _ = dist (center T z+θe) (center T z+0) := by simp
        _ = dist θe 0 := dist_add_left _ _ _
        _ ≤ _ := (euclideanDist_sup_comparison θe 0).1.trans θe_norm.le
    have ht := dist_triangle (center T k.1) (center T z+θe) (center T z)
    have hT : 3+θ < T := by unfold T θ; norm_num
    linarith

/-- Global far-detour clearance: avoiding interiors of all periodic
enlarged depth-two prisms gives clearance >=sigma from the actual
periodic attractor, not merely from a finite set of centers. -/
theorem global_detour_clearance (hne : Nonempty J) (x : V)
    (hout : ∀ k : PeriodIndex, x ∉ interior (periodicExpanded k)) :
    σ ≤ dE x C := by
  apply dE_lower (C_nonempty hne)
  intro y hy
  obtain ⟨z,f,hf,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨w,u,hw,hu,he⟩ := F_word_cover 2 hf
  let v := x-center T z
  have hE : v ∉ interior (W w '' E) := by
    intro h
    apply hout (z,⟨w,hw⟩)
    change x ∈ interior ((ContinuousAffineEquiv.constVAdd ℝ V (center T z)) '' (W w '' E))
    rw [← (show (ContinuousAffineEquiv.constVAdd ℝ V (center T z)) '' interior (W w '' E) =
      interior ((ContinuousAffineEquiv.constVAdd ℝ V (center T z)) '' (W w '' E)) from
      (ContinuousAffineEquiv.constVAdd ℝ V (center T z)).toHomeomorph.image_interior _)]
    exact ⟨v,h,by change center T z+(x-center T z)=x; abel⟩
  have hfP : f ∈ W w '' P := ⟨u,F_subset_P hu,he⟩
  have hd := outside_interior_expanded_clearance hw hE hfP
  change σ ≤ euclideanDist x (center T z+f)
  calc
    _ ≤ euclideanDist v f := hd
    _ = euclideanDist (center T z+v) (center T z+f) := (euclidean_translate _ _ _).symm
    _ = _ := by congr 1; dsimp [v]; abel

#print axioms root_diameter
#print axioms expanded_depth_two_diameter
#print axioms outside_interior_expanded_clearance
#print axioms nearRoot_convex
#print axioms theta_mem_nearRoot
#print axioms expanded_depth_two_in_nearRoot
#print axioms nearRoot_segment_bound
#print axioms periodic_expanded_locallyFinite
#print axioms periodic_expanded_disjoint
#print axioms global_theta_endpoint_outside
#print axioms global_detour_clearance
#print axioms near_point_outside_expanded
#print axioms outside_expanded_clearance
#print axioms expanded_depth_two_disjoint
#print axioms theta_endpoint_outside_expanded
#print axioms near_P_remote_clearance
#print axioms local_detour_clearance
#print axioms nearest_grid_segment
#print axioms far_point_outside_expanded
#print axioms choose_level
#print axioms nearest_actual_complement
#print axioms near_complement_normalization
#print axioms same_level_gap
#print axioms normalized_level_gap
#print axioms normalized_other_period_gap
#print axioms expanded_depth_two_near
#print axioms expanded_depth_two_near_F
end
end HardyAnchorNetGeometry

end AvkhadievHardyProblem8
