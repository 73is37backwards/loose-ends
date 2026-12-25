module

public import problems.radnaasumberel_weighted_hull_areas.lean.ExtremeCoordinates

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace Radnaasumberel

lemma hullArea_affine (b a c:P) (S:Set P) :
    hullArea (affineCols b a c '' S)=|orient b a c| * hullArea S := by
  unfold hullArea
  rw [←AffineMap.image_convexHull,measureReal_def,affineCols_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),←measureReal_def]

def Blinear : ℝ→ₗ[ℝ] P where
  toFun := B
  map_add' x y:=by ext <;> simp [B]; ring
  map_smul' r x:=by ext <;> simp [B]

/-- For an irredundant support with more than three points, there is a slide
    preserving the exact Lebesgue area of the hull and improving any objective
    convex in the moving support position; another support becomes redundant. -/
theorem geometric_slide (S : Finset P) (hcard:3<S.card)
    (hirr:∀ b∈S,b∉convexHull ℝ (↑(S.erase b):Set P))
    (f:P→P→ℝ) (hf:∀ b,ConvexOn ℝ univ (f b)) :
    ∃ b∈S,∃ z, f b b≤f b z ∧ hullArea (insert z (↑(S.erase b):Set P))=hullArea (↑S:Set P) ∧
      z∉S.erase b ∧ ∃ q∈S.erase b,q∈convexHull ℝ (insert z (↑((S.erase b).erase q):Set P)) := by
  classical
  obtain ⟨b,hb,a,ha,c,hc,hor,hcoord⟩:=extreme_coords S hcard hirr
  have hc':c∈S.erase b := (Finset.mem_erase.mp hc).2
  let F:=affineCols b a c
  let G:=coords b a c
  let T:Finset P:=(S.erase b).image G
  have hFG (x:P):F (G x)=x:=coords_reproduce hor x
  have hF:=affine_coord_inj hor
  have hG:=coords_inj hor
  have hTA:A∈T:=Finset.mem_image.mpr ⟨a,ha,coords_a hor⟩
  have hTC:C∈T:=Finset.mem_image.mpr ⟨c,hc',coords_c hor⟩
  have hTcard:2<T.card:=by
    rw [show T=(S.erase b).image G by rfl,Finset.card_image_of_injective _ hG,Finset.card_erase_of_mem hb]
    omega
  have hTpos:∀q∈T,q≠A→q≠C→0<q.1 ∧ 0<q.2 ∧ 1<level q:=by
    intro q hq hqa hqc
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    have hpa:p≠a:=by intro he;apply hqa;rw [he];exact coords_a hor
    have hpc:p≠c:=by intro he;apply hqc;rw [he];exact coords_c hor
    exact hcoord p hp hpa hpc
  let g:ℝ→ℝ:=fun t=>f b (F (B t))
  have hg:ConvexOn ℝ univ g:=by
    have H:ConvexOn ℝ (F.comp Blinear.toAffineMap ⁻¹' (univ:Set P)) ((f b)∘(F.comp Blinear.toAffineMap)) :=
      (hf b).comp_affineMap (F.comp Blinear.toAffineMap)
    simpa [g,Function.comp_def,Blinear] using H
  obtain ⟨t,ht,htArea,htnot,q0,hq0,hq0hull⟩ := slide_endpoint T hTA hTC hTcard hTpos g hg
  let z:=F (B t)
  have hFb0:F (B 0)=b:=by simpa [B] using affineCols0 b a c
  have hFT:F '' (↑T:Set P)=(↑(S.erase b):Set P):=by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
      rw [hFG];exact hp
    · intro hx;exact ⟨G x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hFG x⟩
  have hF0:F '' insert (B 0) (↑T:Set P)=(↑S:Set P):=by
    rw [image_insert_eq,hFb0,hFT,←Finset.coe_insert,Finset.insert_erase hb]
  have hFt:F '' insert (B t) (↑T:Set P)=insert z (↑(S.erase b):Set P):=by
    rw [image_insert_eq,hFT]
  refine ⟨b,hb,z,?_,?_,?_,?_⟩
  · simpa [g,hFb0,z] using ht
  · rw [←hFt,←hF0,hullArea_affine,hullArea_affine,htArea]
  · intro hn
    change z∈(↑(S.erase b):Set P) at hn
    rw [←hFT] at hn
    obtain ⟨p,hp,he⟩:=hn
    apply htnot
    have h : p=B t:=hF he
    rwa [←h]
  · obtain ⟨q,hq,he⟩:=Finset.mem_image.mp hq0
    refine ⟨q,hq,?_⟩
    have hqImage:F q0=q:=by rw [←he,hFG]
    have hFE:F '' (↑(T.erase q0):Set P)=(↑((S.erase b).erase q):Set P):=by
      ext x;constructor
      · rintro ⟨y,hy,rfl⟩
        have hy':y∈T.erase q0:=hy
        obtain ⟨hneq,hyT⟩:=Finset.mem_erase.mp hy'
        apply Finset.mem_erase.mpr
        exact ⟨fun h=>hneq (hF (h.trans hqImage.symm)),by change F y∈(↑(S.erase b):Set P); rw [←hFT];exact ⟨y,hyT,rfl⟩⟩
      · intro hx
        have hx':x∈(S.erase b).erase q:=hx
        obtain ⟨hneq,hxS⟩:=Finset.mem_erase.mp hx'
        refine ⟨G x,Finset.mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨x,hxS,rfl⟩⟩,hFG x⟩
        intro he'
        exact hneq ((hFG x).symm.trans ((congrArg F he').trans hqImage))
    have hh:F q0∈F '' convexHull ℝ (insert (B t) (↑(T.erase q0):Set P)):=⟨q0,hq0hull,rfl⟩
    rw [AffineMap.image_convexHull,image_insert_eq,hFE,hqImage] at hh
    exact hh

#print axioms geometric_slide
end Radnaasumberel
