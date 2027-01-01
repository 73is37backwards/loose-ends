module
public import problems.erdos_fejes_toth_two_nearest.lean.Shift
@[expose] public section

namespace EFTNearest
open scoped BigOperators

/-- Axis-aligned closed square of positive side length. -/
structure Square where
  center : Point
  side : ℝ
  side_pos : 0 < side

def Square.set (Q : Square) : Set Point :=
  {x | ∀ j : Fin 2, |x j - Q.center j| ≤ Q.side/2}

def Square.interior (Q : Square) : Set Point :=
  {x | ∀ j : Fin 2, |x j - Q.center j| < Q.side/2}

def Square.expand (Q : Square) (t : ℝ) (ht : 0 ≤ t) : Square :=
  ⟨Q.center, Q.side+2*t, by linarith [Q.side_pos]⟩

/-- The usual inner and outer Jordan-content approximation by finite squares.
Overlaps of boundary edges in the inner approximants are allowed. The
outer approximants need not be disjoint; their summed areas suffice. -/
structure JordanArea (D : Set Point) (T : ℝ) : Prop where
  compact : IsCompact D
  area_pos : 0 < T
  outer : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ q : Fin m → Square,
    (∀ x ∈ D, ∃ j, x ∈ (q j).set) ∧ (∑ j, (q j).side^2) ≤ T+ε
  inner : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ q : Fin m → Square,
    (∀ j, (q j).set ⊆ D) ∧
    (∀ i j, i ≠ j → Disjoint (q i).interior (q j).interior) ∧
    T-ε ≤ ∑ j, (q j).side^2

/-- Explicit published premise: Erdős–Fejes Tóth (1956), equation (4),
for any finite family of non-overlapping disks contained in a square. -/
def SquarePackingPremise : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (c : Fin n → Point) (r : Fin n → ℝ)
    (Q : Square), (∀ i ∈ s, 0 ≤ r i) →
    (∀ i ∈ s, Metric.closedBall (c i) (r i) ⊆ Q.set) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i+r j ≤ dist (c i) (c j)) →
    (∑ i ∈ s, r i)^2 ≤ (s.card : ℝ)*Q.side^2/Real.sqrt 12

private lemma coord_dist_le (x y : Point) (j : Fin 2) :
    |x j-y j| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y j

/-- A disk centered at a point of a square lies in its enlarged square. -/
theorem Square.ball_subset_expand (Q : Square) {t : ℝ} (ht : 0 ≤ t)
    {p : Point} (hp : p ∈ Q.set) :
    Metric.closedBall p t ⊆ (Q.expand t ht).set := by
  intro x hx j
  have H := (coord_dist_le x p j).trans (Metric.mem_closedBall.mp hx)
  have H' := hp j
  change |x j-Q.center j| ≤ (Q.side+2*t)/2
  calc
    |x j-Q.center j| = |(x j-p j)+(p j-Q.center j)| := by congr 1; ring
    _ ≤ |x j-p j|+|p j-Q.center j| := abs_add_le _ _
    _ ≤ (Q.side+2*t)/2 := by linarith

private lemma sqrt_twelve : Real.sqrt 12 = 2*Real.sqrt 3 := by
  rw [show (12 : ℝ)=4*3 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

private noncomputable def packingConstant : ℝ := Real.sqrt (2/Real.sqrt 3)
private lemma packingConstant_pos : 0 < packingConstant := by unfold packingConstant; positivity

private lemma pack_sum_le (packing : SquarePackingPremise)
    {n : ℕ} (s : Finset (Fin n)) (c : Fin n→Point) (r : Fin n→ℝ) (Q : Square)
    (hr : ∀ i∈s, 0 ≤ r i)
    (hQ : ∀ i∈s, Metric.closedBall (c i) (r i) ⊆ Q.set)
    (hsep : ∀ i∈s, ∀ j∈s, i ≠ j → r i+r j ≤ dist (c i) (c j)) :
    2*(∑ i∈s,r i) ≤ packingConstant*Q.side*Real.sqrt s.card := by
  have hsum : 0 ≤ ∑ i∈s,r i := Finset.sum_nonneg hr
  have H := packing n s c r Q hr hQ hsep
  have hcs : 0 ≤ packingConstant*Q.side*Real.sqrt (s.card : ℝ) := by
    exact mul_nonneg (mul_nonneg packingConstant_pos.le Q.side_pos.le) (Real.sqrt_nonneg _)
  have H1 : (2*(∑ i∈s,r i))^2 ≤ (packingConstant*Q.side*Real.sqrt (s.card : ℝ))^2 := by
    calc
      _ = 4*(∑ i∈s,r i)^2 := by ring
      _ ≤ 4*((s.card : ℝ)*Q.side^2/Real.sqrt 12) := by gcongr
      _ = (packingConstant*Q.side*Real.sqrt (s.card : ℝ))^2 := by
        rw [sqrt_twelve, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hK : packingConstant^2=2/Real.sqrt 3 := Real.sq_sqrt (by positivity)
        rw [hK]
        ring
  exact (sq_le_sq₀ (by linarith) hcs).mp H1

set_option maxHeartbeats 800000 in
/-- Upper bound on an arbitrary family of translated disks, with the
nearest-distance relation and containment properties separated from packing. -/
theorem nearest_upper_eventually_of_outer_disks (packing : SquarePackingPremise)
    {D : Set Point} {T : ℝ} (hD : IsCompact D) (hT : 0 ≤ T)
    (hout : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ q : Fin m → Square,
      (∀ x ∈ D, ∃ j, x ∈ (q j).set) ∧ (∑ j, (q j).side^2) ≤ T+ε) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Point,
      (∀ i,p i∈D) → ∀ d : NearestData p, ∀ c : Fin n→Point, ∀ r : Fin n→ℝ,
      (∀ i,r i=(d.a i+d.b i)/4) →
      (∀ i,Metric.closedBall (c i) (r i) ⊆ Metric.closedBall (p i) (d.b i/2)) →
      (∀ i j,i≠j → r i+r j≤dist (c i) (c j)) →
      nearestSum d ≤ (Real.sqrt (2*T/Real.sqrt 3)+ε)*Real.sqrt n := by
  classical
  intro ε he
  let L : ℝ := Real.sqrt (2*T/Real.sqrt 3)+ε/2
  have hL : 0 < L := by dsimp [L]; positivity
  let A : ℝ := L^2*Real.sqrt 3/2
  have hA : T < A := by
    have hs : 0 ≤ 2*T/Real.sqrt 3 := by positivity
    have hSq := Real.sq_sqrt hs
    have hS : 0 ≤ Real.sqrt (2*T/Real.sqrt 3) := Real.sqrt_nonneg _
    have H : (Real.sqrt (2*T/Real.sqrt 3))^2 < L^2 := by dsimp [L]; nlinarith
    rw [hSq] at H
    have H' := mul_lt_mul_of_pos_right H (show 0 < Real.sqrt 3 by positivity)
    dsimp [A]
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne] at H'
    linarith
  obtain ⟨m,q,hcover,harea⟩ := hout ((A-T)/2) (by linarith)
  let S : ℝ := ∑ j : Fin m,(q j).side
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => le_of_lt (Square.side_pos _))
  let t : ℝ := min 1 ((A-T)/(8*(S+m+1)))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (A-T)/(8*(S+m+1)) := min_le_right _ _
  have ht3 := (le_div_iff₀ (show 0<8*(S+(m:ℝ)+1) by positivity)).mp ht2
  have hexpand : (∑ j : Fin m, ((q j).expand t ht.le).side^2) ≤ A := by
    have H : (∑ j : Fin m, ((q j).expand t ht.le).side^2) =
        (∑ j : Fin m,(q j).side^2) + 4*t*S + 4*(m:ℝ)*t^2 := by
      simp only [Square.expand]
      have hterm (j : Fin m) : ((q j).side+2*t)^2=(q j).side^2+4*t*(q j).side+4*t^2 := by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
      dsimp [S]
      ring
    rw [H]
    have Ht : t^2 ≤ t := by nlinarith
    have Hm := mul_le_mul_of_nonneg_left Ht (show 0 ≤ 4*(m:ℝ) by positivity)
    linarith
  obtain ⟨R,hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Point) |>.mp hD.isBounded
  let B : ℝ := |R|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbd (x : Point) (hx : x∈D) : dist x 0 ≤ B := by
    have H := Metric.mem_closedBall.mp (hR hx)
    dsimp [B]
    linarith [le_abs_self R]
  let Q : Square := ⟨0,4*B,by positivity⟩
  let U : ℝ := packingConstant*Q.side/t
  have hU : 0 < U := by dsimp [U]; positivity [packingConstant_pos,Q.side_pos]
  let K : ℝ := 2*B*U^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*K/ε)^2 + 1)
  refine ⟨N,?_⟩
  intro n hn p hp d c r hr hcontain hsep
  have ha0 (i : Fin n) : 0 ≤ d.a i := (d.a_pos i).le
  have hb0 (i : Fin n) : 0 ≤ d.b i := (ha0 i).trans (d.a_le_b i)
  have hr0 (i : Fin n) : 0 ≤ r i := by rw [hr i]; exact div_nonneg (add_nonneg (ha0 i) (hb0 i)) (by norm_num)
  have hbB (i : Fin n) : d.b i ≤ 2*B := by
    obtain ⟨j,_,_,heq⟩ := d.attained i
    rw [heq]
    calc
      dist (p i) (p j) ≤ dist (p i) 0 + dist 0 (p j) := dist_triangle _ _ _
      _ ≤ 2*B := by rw [dist_comm 0]; linarith [hbd (p i) (hp i),hbd (p j) (hp j)]
  have hrQ (i : Fin n) : Metric.closedBall (c i) (r i) ⊆ Q.set := by
    intro x hx j
    have H := Metric.mem_closedBall.mp (hcontain i hx)
    have H' := dist_triangle x (p i) (0 : Point)
    have H'' := hbd (p i) (hp i)
    have Hc := coord_dist_le x (0 : Point) j
    change |x j-(0 : Point) j| ≤ (4*B)/2
    linarith [hbB i]
  let good := Finset.univ.filter (fun i : Fin n => d.b i/2 ≤ t)
  let bad := Finset.univ.filter (fun i : Fin n => ¬ d.b i/2 ≤ t)
  have hbad_sum : (bad.card : ℝ)*t ≤ 2*(∑ i∈bad,r i) := by
    rw [Finset.mul_sum]
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hbi := (Finset.mem_filter.mp hi).2
    rw [hr i]
    linarith [ha0 i]
  have hbad_pack := pack_sum_le packing bad c r Q (fun i _ => hr0 i)
    (fun i _ => hrQ i) (fun i _ j _ hij => hsep i j hij)
  have hbad_card : (bad.card : ℝ) ≤ U^2 := by
    have hM : 0 ≤ (bad.card : ℝ) := Nat.cast_nonneg _
    have hM2 := Real.sq_sqrt hM
    have hMs : Real.sqrt (bad.card : ℝ) ≤ U := by
      by_cases h0 : bad.card = 0
      · simp [h0,hU.le]
      have hpos : 0 < Real.sqrt (bad.card : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero h0)
      unfold U
      apply (le_div_iff₀ ht).2
      apply (mul_le_mul_iff_left₀ hpos).mp
      calc
        Real.sqrt (bad.card : ℝ)*t*Real.sqrt (bad.card : ℝ) = (bad.card : ℝ)*t := by
          calc
            _ = (Real.sqrt (bad.card : ℝ))^2*t := by ring
            _ = _ := by rw [hM2]
        _ ≤ packingConstant*Q.side*Real.sqrt (bad.card : ℝ) := hbad_sum.trans hbad_pack
    rw [← hM2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hMs 2
  have hbad_bound : 2*(∑ i∈bad,r i) ≤ K := by
    calc
      2*(∑ i∈bad,r i) = ∑ i∈bad, 2*r i := Finset.mul_sum _ _ _
      _ ≤ ∑ _i∈bad, 2*B := Finset.sum_le_sum (fun i _ => by rw [hr i]; linarith [d.a_le_b i,hbB i])
      _ = (bad.card : ℝ)*(2*B) := by simp
      _ ≤ K := by unfold K; nlinarith [mul_le_mul_of_nonneg_right hbad_card (show 0≤2*B by positivity)]
  choose cell hcell using fun i : Fin n => hcover (p i) (hp i)
  let F : Fin m → Finset (Fin n) := fun j => good.filter (fun i => cell i=j)
  have hfiber (j : Fin m) : 2*(∑ i∈F j,r i) ≤
      packingConstant*((q j).expand t ht.le).side*Real.sqrt ((F j).card : ℝ) := by
    apply pack_sum_le packing (F j) c r _ (fun i _ => hr0 i)
    · intro i hi
      have hFi := Finset.mem_filter.mp hi
      have hgood := (Finset.mem_filter.mp hFi.1).2
      have hpc : p i∈(q j).set := by rw [← hFi.2]; exact hcell i
      refine (hcontain i).trans ?_
      refine Set.Subset.trans ?_ ((q j).ball_subset_expand ht.le hpc)
      intro x hx
      exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans hgood)
    · exact fun i _ j _ hij => hsep i j hij
  have hcnt : (∑ j : Fin m, ((F j).card : ℝ)) ≤ n := by
    have hc' : good.card = ∑ j : Fin m, (F j).card :=
      Finset.card_eq_sum_card_fiberwise (s:=good) (t:=Finset.univ) (f:=cell)
        (fun _ _ => Finset.mem_univ _)
    have hc'' : (∑ j : Fin m, (F j).card) ≤ n := by
      rw [← hc']; simpa using Finset.card_le_univ good
    exact_mod_cast hc''
  have hgood_bound : 2*(∑ i∈good,r i) ≤ L*Real.sqrt n := by
    calc
      2*(∑ i∈good,r i) = ∑ j : Fin m,2*(∑ i∈F j,r i) := by
        rw [← Finset.mul_sum]
        rw [Finset.sum_fiberwise good cell r]
      _ ≤ ∑ j : Fin m,packingConstant*((q j).expand t ht.le).side*Real.sqrt ((F j).card : ℝ) :=
        Finset.sum_le_sum (fun j _ => hfiber j)
      _ = packingConstant*(∑ j : Fin m,((q j).expand t ht.le).side*Real.sqrt ((F j).card : ℝ)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ packingConstant*(Real.sqrt (∑ j : Fin m,((q j).expand t ht.le).side^2)*
          Real.sqrt (∑ j : Fin m,(Real.sqrt ((F j).card : ℝ))^2)) := by
        apply mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) packingConstant_pos.le
      _ ≤ packingConstant*(Real.sqrt A*Real.sqrt (n:ℝ)) := by
        have hCntSq : (∑ j : Fin m,(Real.sqrt ((F j).card : ℝ))^2) ≤ n := by
          simp only [Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcnt
        apply mul_le_mul_of_nonneg_left _ packingConstant_pos.le
        exact mul_le_mul (Real.sqrt_le_sqrt hexpand) (Real.sqrt_le_sqrt hCntSq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = L*Real.sqrt n := by
        have hEq : packingConstant*Real.sqrt A=L := by
          unfold packingConstant A
          rw [← Real.sqrt_mul (by positivity : 0≤2/Real.sqrt 3)]
          have H : (2/Real.sqrt 3)*(L^2*Real.sqrt 3/2)=L^2 := by
            have hne : Real.sqrt 3 ≠0 := by positivity
            field_simp
          rw [H,Real.sqrt_sq hL.le]
        rw [← mul_assoc,hEq]
  have hsplit : nearestSum d = 2*(∑ i∈good,r i)+2*(∑ i∈bad,r i) := by
    rw [← mul_add]
    rw [show (∑ i∈good,r i)+(∑ i∈bad,r i)=∑ i,r i from
      Finset.sum_filter_add_sum_filter_not _ _ _]
    rw [Finset.mul_sum]
    unfold nearestSum
    apply Finset.sum_congr rfl
    intro i _
    rw [hr i]
    ring
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hKN : (2*K/ε)^2 ≤ (n:ℝ) := by linarith
  have hKS : 2*K/ε≤Real.sqrt (n:ℝ) :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hKN
  have hKS' := (div_le_iff₀ he).mp hKS
  have hsplit' := add_le_add hgood_bound hbad_bound
  rw [hsplit]
  dsimp [L] at hsplit'
  nlinarith

/-- Positive-area version with the Jordan-content interface. -/
theorem nearest_upper_eventually_of_disks (packing : SquarePackingPremise)
    {D : Set Point} {T : ℝ} (J : JordanArea D T) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Point,
      (∀ i,p i∈D) → ∀ d : NearestData p, ∀ c : Fin n→Point, ∀ r : Fin n→ℝ,
      (∀ i,r i=(d.a i+d.b i)/4) →
      (∀ i,Metric.closedBall (c i) (r i) ⊆ Metric.closedBall (p i) (d.b i/2)) →
      (∀ i j,i≠j → r i+r j≤dist (c i) (c j)) →
      nearestSum d ≤ (Real.sqrt (2*T/Real.sqrt 3)+ε)*Real.sqrt n :=
  nearest_upper_eventually_of_outer_disks packing J.compact J.area_pos.le J.outer

/-- Only compactness, nonnegative area, and outer square content are needed for
the upper asymptotic estimate. In particular this covers Jordan-null sets. -/
theorem nearest_upper_eventually_of_outer (packing : SquarePackingPremise)
    {D : Set Point} {T : ℝ} (hD : IsCompact D) (hT : 0 ≤ T)
    (hout : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ q : Fin m → Square,
      (∀ x ∈ D, ∃ j, x ∈ (q j).set) ∧ (∑ j, (q j).side^2) ≤ T+ε) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Point,
      (∀ i,p i∈D) → ∀ d : NearestData p,
      nearestSum d ≤ (Real.sqrt (2*T/Real.sqrt 3)+ε)*Real.sqrt n := by
  intro ε he
  obtain ⟨N,hN⟩ := nearest_upper_eventually_of_outer_disks packing hD hT hout ε he
  refine ⟨N,?_⟩
  intro n hn p hp d
  exact hN n hn p hp d (shiftedCenter d) (radius d) (fun _ => rfl)
    (shifted_contained d) (fun i j hij => shifted_disjoint d hij)

/-- Upper asymptotic bound for the arithmetic mean of the two nearest distances. -/
theorem nearest_upper_eventually (packing : SquarePackingPremise)
    {D : Set Point} {T : ℝ} (J : JordanArea D T) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Point,
      (∀ i,p i∈D) → ∀ d : NearestData p,
      nearestSum d ≤ (Real.sqrt (2*T/Real.sqrt 3)+ε)*Real.sqrt n := by
  intro ε he
  obtain ⟨N,hN⟩ := nearest_upper_eventually_of_disks packing J ε he
  refine ⟨N,?_⟩
  intro n hn p hp d
  exact hN n hn p hp d (shiftedCenter d) (radius d) (fun _ => rfl)
    (shifted_contained d) (fun i j hij => shifted_disjoint d hij)


end EFTNearest
