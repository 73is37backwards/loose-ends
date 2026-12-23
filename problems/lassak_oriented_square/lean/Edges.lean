module

public import problems.lassak_oriented_square.lean.WidthBound

set_option warningAsError true
@[expose] public section

namespace LassakWidth

/-- Reflections in either coordinate axis preserve the hypotheses. -/
theorem corner_bound_abs (a b c d D : ℝ)
    (hD : 0 ≤ D)
    (h₁ : a^2 + b^2 ≤ D^2)
    (h₂ : c^2 + d^2 ≤ D^2)
    (h₃ : (a-c)^2 + (b-d)^2 ≤ D^2) :
    |a| + |d| ≤ C * D := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg ha, abs_of_nonneg hd]
    exact corner_bound a b c d D hD h₁ h₂ h₃
  · rw [abs_of_nonneg ha, abs_of_nonpos hd]
    exact corner_bound a (-b) c (-d) D hD (by nlinarith only [h₁])
      (by nlinarith only [h₂]) (by nlinarith only [h₃])
  · rw [abs_of_nonpos ha, abs_of_nonneg hd]
    exact corner_bound (-a) b (-c) d D hD (by nlinarith only [h₁])
      (by nlinarith only [h₂]) (by nlinarith only [h₃])
  · rw [abs_of_nonpos ha, abs_of_nonpos hd]
    exact corner_bound (-a) (-b) (-c) (-d) D hD (by nlinarith only [h₁])
      (by nlinarith only [h₂]) (by nlinarith only [h₃])

/-- Perpendicular coordinate widths of three vertices; each width is the
maximum of the three coordinate differences. -/
noncomputable def width3 (x y z : ℝ) : ℝ := max |x-y| (max |x-z| |y-z|)

lemma width3_eq (x y z : ℝ) :
    width3 x y z = max x (max y z) - min x (min y z) := by
  unfold width3
  rcases le_total x y with hxy|hyx <;>
    rcases le_total x z with hxz|hzx <;>
    rcases le_total y z with hyz|hzy
  all_goals
    first
    | rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]
    | rw [abs_of_nonpos (by linarith : x-y ≤ 0)]
  all_goals
    first
    | rw [abs_of_nonneg (by linarith : 0 ≤ x-z)]
    | rw [abs_of_nonpos (by linarith : x-z ≤ 0)]
  all_goals
    first
    | rw [abs_of_nonneg (by linarith : 0 ≤ y-z)]
    | rw [abs_of_nonpos (by linarith : y-z ≤ 0)]
  all_goals simp only [max_def,min_def]; split_ifs <;> linarith

/-- For sums of two maxima, every candidate pair is an upper-bounded sum. -/
lemma sum_max3_le (a b c x y z B : ℝ)
    (hax : a+x ≤ B) (hay : a+y ≤ B) (haz : a+z ≤ B)
    (hbx : b+x ≤ B) (hby : b+y ≤ B) (hbz : b+z ≤ B)
    (hcx : c+x ≤ B) (hcy : c+y ≤ B) (hcz : c+z ≤ B) :
    max a (max b c) + max x (max y z) ≤ B := by
  rw [← le_sub_iff_add_le]
  apply max_le <;> try apply max_le
  all_goals rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  all_goals apply max_le <;> try apply max_le
  all_goals linarith

/-- Two (possibly coincident) edges of a triangle meeting at the first vertex. -/
theorem pair_width_bound (a b c : ℝ × ℝ) (D : ℝ)
    (hD : 0 ≤ D)
    (hab : (a.1-b.1)^2+(a.2-b.2)^2 ≤ D^2)
    (hac : (a.1-c.1)^2+(a.2-c.2)^2 ≤ D^2)
    (hbc : (b.1-c.1)^2+(b.2-c.2)^2 ≤ D^2) :
    |a.1-b.1| + |a.2-c.2| ≤ C * D := by
  exact corner_bound_abs (a.1-b.1) (a.2-b.2) (a.1-c.1) (a.2-c.2) D
    hD hab hac (by nlinarith only [hbc])

/-- Same edge for the two perpendicular projection spans. -/
theorem same_edge_bound (a b : ℝ × ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hab : (a.1-b.1)^2+(a.2-b.2)^2 ≤ D^2) :
    |a.1-b.1| + |a.2-b.2| ≤ C*D :=
  pair_width_bound a b b D hD hab hab (by simp; positivity)

/-- The sum of the widths in perpendicular directions is bounded by the
diameter times `(√3+1)/√2`. -/
theorem width_bound (a b c : ℝ × ℝ) (D : ℝ)
    (hD : 0 ≤ D)
    (hab : (a.1-b.1)^2+(a.2-b.2)^2 ≤ D^2)
    (hac : (a.1-c.1)^2+(a.2-c.2)^2 ≤ D^2)
    (hbc : (b.1-c.1)^2+(b.2-c.2)^2 ≤ D^2) :
    width3 a.1 b.1 c.1 + width3 a.2 b.2 c.2 ≤ C * D := by
  have hba : (b.1-a.1)^2+(b.2-a.2)^2 ≤ D^2 := by nlinarith only [hab]
  have hca : (c.1-a.1)^2+(c.2-a.2)^2 ≤ D^2 := by nlinarith only [hac]
  have hcb : (c.1-b.1)^2+(c.2-b.2)^2 ≤ D^2 := by nlinarith only [hbc]
  unfold width3
  apply sum_max3_le
  · exact same_edge_bound a b D hD hab
  · exact pair_width_bound a b c D hD hab hac hbc
  · simpa only [abs_sub_comm a.1 b.1] using pair_width_bound b a c D hD hba hbc hac
  · exact pair_width_bound a c b D hD hac hab hcb
  · exact same_edge_bound a c D hD hac
  · simpa only [abs_sub_comm a.1 c.1, abs_sub_comm b.2 c.2] using
      pair_width_bound c a b D hD hca hcb hab
  · simpa only [abs_sub_comm a.2 b.2] using pair_width_bound b c a D hD hbc hba hca
  · simpa only [abs_sub_comm a.2 c.2, abs_sub_comm b.1 c.1] using
      pair_width_bound c b a D hD hcb hca hba
  · exact same_edge_bound b c D hD hbc

/-- For three reals summing to zero, their absolute values have sum equal
to twice the maximum absolute value. -/
lemma abs_sum_zero (x y z : ℝ) (h : x+y+z=0) :
    |x|+|y|+|z| = 2*max |x| (max |y| |z|) := by
  rcases le_total 0 x with hx|hx <;>
    rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz
  all_goals
    first
    | rw [abs_of_nonneg hx]
    | rw [abs_of_nonpos hx]
  all_goals
    first
    | rw [abs_of_nonneg hy]
    | rw [abs_of_nonpos hy]
  all_goals
    first
    | rw [abs_of_nonneg hz]
    | rw [abs_of_nonpos hz]
  all_goals simp only [max_def]; split_ifs <;> linarith

/-- Three edge vectors with zero sum and norm at most D. -/
theorem edge_l1_bound (a b c : ℝ × ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hx : a.1+b.1+c.1=0) (hy : a.2+b.2+c.2=0)
    (ha : a.1^2+a.2^2 ≤ D^2) (hb : b.1^2+b.2^2 ≤ D^2)
    (hc : c.1^2+c.2^2 ≤ D^2) :
    |a.1|+|a.2|+|b.1|+|b.2|+|c.1|+|c.2| ≤ 2*C*D := by
  have h := width_bound (0,0) a (-c.1,-c.2) D hD
    (by simp; nlinarith only [ha]) (by simp; nlinarith only [hc])
    (by
      have hx' : a.1 - -c.1 = -b.1 := by linarith
      have hy' : a.2 - -c.2 = -b.2 := by linarith
      simp only [hx', hy', neg_sq]
      exact hb)
  dsimp [width3] at h
  have heq1 : |a.1 - -c.1| = |b.1| := by
    rw [show a.1 - -c.1 = -b.1 by linarith, abs_neg]
  have heq2 : |a.2 - -c.2| = |b.2| := by
    rw [show a.2 - -c.2 = -b.2 by linarith, abs_neg]
  simp only [zero_sub, abs_neg, heq1, heq2, max_comm |c.1| |b.1|,
    max_comm |c.2| |b.2|] at h
  linarith only [h, abs_sum_zero a.1 b.1 c.1 hx, abs_sum_zero a.2 b.2 c.2 hy]

end LassakWidth
