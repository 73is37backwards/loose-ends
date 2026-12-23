module
public import problems.lassak_oriented_square.lean.HellyReduction
set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators
namespace LassakWidth.Helly

noncomputable def length (n:Plane) : ℝ := Real.sqrt (n.1^2+n.2^2)

theorem length_smul {l:ℝ} (hl:0≤l) (n:Plane) : length (l • n)=l*length n := by
  unfold length
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show (l*n.1)^2+(l*n.2)^2=l^2*(n.1^2+n.2^2) by ring,
    Real.sqrt_mul (sq_nonneg l),Real.sqrt_sq hl]

theorem dot_sum_left {ι:Type*} [Fintype ι] (n:ι→Plane) (x:Plane) :
    dot (∑ i,n i) x=∑ i,dot (n i) x := by
  unfold dot
  rw [Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]

theorem sum_support_nonneg {ι:Type*} [Fintype ι] {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty)
    (n:ι→Plane) (l:ι→ℝ) (hl:∀ i,0≤l i) (hSum:(∑ i,l i • n i)=0) :
    0≤∑ i,l i*support K (n i) := by
  obtain ⟨x,hx⟩ := hne
  have h0 := dot_sum_left (fun i => l i • n i) x
  rw [hSum,dot_zero] at h0
  simp_rw [dot_smul_left] at h0
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (support_upper hc (n i) hx) (hl i))
  linarith

/-- A positive dependence of supporting normals has total support at least
one scaled normal length, for each index (unit minimal width). -/
theorem scaled_normal_le_sum {ι:Type*} [Fintype ι] {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty)
    (hw:WidthAtLeast K 1) (n:ι→Plane) (l:ι→ℝ) (hl:∀ i,0≤l i) (hSum:(∑ i,l i • n i)=0) (i:ι) :
    length (l i • n i) ≤ ∑ j,l j*support K (n j) := by
  classical
  obtain ⟨x,hx,hxE⟩ := support_attained hc hne (-n i)
  have he : dot (n i) x = -support K (-n i) := by rw [dot_neg_left] at hxE; linarith
  have h0 := dot_sum_left (fun j => l j • n j) x
  rw [hSum,dot_zero] at h0
  simp_rw [dot_smul_left] at h0
  have hterm (j:ι) : 0≤l j*(support K (n j)-dot (n j) x) :=
    mul_nonneg (hl j) (sub_nonneg.mpr (support_upper hc (n j) hx))
  have hT := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
  have hsum : (∑ j,l j*(support K (n j)-dot (n j) x))=∑ j,l j*support K (n j) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [←h0,sub_zero]
  rw [he,hsum,sub_neg_eq_add] at hT
  have hw' : length (n i)≤support K (n i)+support K (-n i) := by
    simpa only [WidthAtLeast,length,one_mul] using hw (n i)
  rw [length_smul (hl i)]
  exact (mul_le_mul_of_nonneg_left hw' (hl i)).trans hT

end LassakWidth.Helly
