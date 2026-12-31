module
public import problems.dense_cyclic_sums.lean.Basic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [Fintype G] [AddCommGroup G]

/-- Every part has at most the specified number of deleted edges at a vertex. -/
def DeletedDegreeLE (F : Finset (Edge G C)) (K : ℝ) : Prop :=
  (∀ x, ((F.filter (fun e => e.1 = x)).card : ℝ) ≤ K) ∧
  (∀ y, ((F.filter (fun e => e.2.1 = y)).card : ℝ) ≤ K) ∧
  (∀ z, ((F.filter (fun e => e.2.2 = z)).card : ℝ) ≤ K)

/-- The finite hypergraph fractional matching/vertex cover LP duality.
The ground parts, allowed edge set, and optimal weights are all explicit. -/
def FractionalDuality : Prop :=
  ∀ (I : DenseInstance G C) (H : Finset (Edge G C)), H ⊆ I.edges →
    ∃ (w : Edge G C → ℝ) (a : C → ℝ) (b c : G → ℝ),
      IsFractionalMatching H w ∧ IsVertexCover H a b c ∧
      totalWeight H w = I.coverWeight a b c

omit [AddCommGroup G] in
private theorem card_inter_lower (A B : Finset G) :
    (A.card : ℝ) + B.card - Fintype.card G ≤ (A ∩ B).card := by
  have H := Finset.card_union_add_card_inter A B
  have hu := Finset.card_le_univ (A ∪ B)
  exact_mod_cast (show (A.card : ℤ) + B.card - Fintype.card G ≤ (A ∩ B).card by omega)

omit [DecidableEq C] [Fintype G] [AddCommGroup G] in
private theorem representative_exists (I : DenseInstance G C) (hX : I.X.Nonempty) :
    ∃ rep : G → C, ∀ a ∈ I.support, rep a ∈ I.X ∧ I.label (rep a) = a := by
  classical
  obtain ⟨x, hx⟩ := hX
  let rep : G → C := fun a => if h : a ∈ I.support then
    Classical.choose (Finset.mem_image.mp h) else x
  refine ⟨rep, ?_⟩
  intro a ha
  have hr := Classical.choose_spec (Finset.mem_image.mp ha)
  simpa [rep, ha] using hr

omit [DecidableEq C] [Fintype G] [AddCommGroup G] in
private theorem representative_inj (I : DenseInstance G C) {rep : G → C}
    (hrep : ∀ a ∈ I.support, rep a ∈ I.X ∧ I.label (rep a) = a) :
    Set.InjOn rep (↑I.support : Set G) := by
  intro a ha b hb he
  calc
    a = I.label (rep a) := (hrep a ha).2.symm
    _ = I.label (rep b) := congrArg I.label he
    _ = b := (hrep b hb).2

omit [Fintype G] [AddCommGroup G] in
private theorem card_filter_not_mem_lower {A : Type*} [DecidableEq A]
    (D : Finset A) (f : A → Edge G C) (hf : Set.InjOn f (↑D : Set A))
    (F : Finset (Edge G C)) (p : Edge G C → Prop) [DecidablePred p]
    (hp : ∀ v ∈ D, p (f v)) :
    (D.card : ℝ) - (F.filter p).card ≤ (D.filter (fun v => f v ∉ F)).card := by
  let Dbad := D.filter (fun v => f v ∈ F)
  have hsub : Dbad.image f ⊆ F.filter p := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have H := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨H.2,hp v H.1⟩
  have hi : Set.InjOn f (↑Dbad : Set A) :=
    hf.mono (by intro a ha; exact (Finset.mem_filter.mp ha).1)
  have hle : Dbad.card ≤ (F.filter p).card := by
    rw [← Finset.card_image_of_injOn hi]
    exact Finset.card_le_card hsub
  have hc : Dbad.card + (D.filter (fun v => f v ∉ F)).card = D.card := by
    exact Finset.card_filter_add_card_filter_not (s:=D) (fun v => f v ∈ F)
  exact_mod_cast (show (D.card : ℤ) - (F.filter p).card ≤
    (D.filter (fun v => f v ∉ F)).card by omega)

private theorem pair_excess_lower {A B D : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (T : Finset B) (U : Finset D)
    (p : D → A) (q : D → B)
    (hp : Set.InjOn p (↑U : Set D)) (hq : Set.InjOn q (↑U : Set D))
    (hpS : ∀ u ∈ U, p u ∈ S) (hqT : ∀ u ∈ U, q u ∈ T)
    (f : A → ℝ) (g : B → ℝ)
    (hf : ∀ a ∈ S, 0 ≤ f a) (hg : ∀ b ∈ T, 0 ≤ g b)
    (t : ℝ) (ht : ∀ u ∈ U, t ≤ f (p u) + g (q u)) :
    (U.card : ℝ) * t ≤ (∑ a ∈ S, f a) + ∑ b ∈ T, g b := by
  have h1 : (∑ u ∈ U, f (p u)) ≤ ∑ a ∈ S, f a := by
    rw [← Finset.sum_image hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hpS)
      (fun a ha _ => hf a ha)
  have h2 : (∑ u ∈ U, g (q u)) ≤ ∑ b ∈ T, g b := by
    rw [← Finset.sum_image hq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hqT)
      (fun b hb _ => hg b hb)
  calc
    _ = ∑ u ∈ U, t := by simp
    _ ≤ ∑ u ∈ U, (f (p u) + g (q u)) := Finset.sum_le_sum ht
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2

private theorem fixedX_bound (I : DenseInstance G C) (F : Finset (Edge G C)) (K : ℝ)
    (hF : DeletedDegreeLE F K) (a : C → ℝ) (b c : G → ℝ)
    (hcover : IsVertexCover (I.edges \ F) a b c)
    {x : C} (hx : x ∈ I.X) (b0 c0 : ℝ)
    (hb : ∀ y ∈ I.Y, b0 ≤ b y) (hc : ∀ z ∈ I.Z, c0 ≤ c z)
    (hα : 0 ≤ 1 - (a x + b0 + c0)) :
    ((I.Y.card : ℝ) + I.Z.card - Fintype.card G - K) *
        (1 - (a x + b0 + c0)) ≤
      (∑ y ∈ I.Y, (b y - b0)) + ∑ z ∈ I.Z, (c z - c0) := by
  classical
  let B := I.Z.image (fun z => z - I.label x)
  let D := I.Y ∩ B
  let f : G → Edge G C := fun y => (x,y,I.label x+y)
  let U := D.filter (fun y => f y ∉ F)
  have hB : B.card = I.Z.card := Finset.card_image_of_injective _ (fun u v h => by simpa using h)
  have hD : (I.Y.card : ℝ) + I.Z.card - Fintype.card G ≤ D.card := by
    change _ ≤ ((I.Y∩B).card : ℝ)
    rw [← hB]
    exact card_inter_lower _ _
  have hf : Set.InjOn f (↑D : Set G) := by
    intro u _ v _ h
    exact congrArg (fun e : Edge G C => e.2.1) h
  have hU : (D.card : ℝ) - K ≤ U.card := by
    have h := card_filter_not_mem_lower D f hf F (fun e => e.1=x) (by intro v hv; rfl)
    linarith [hF.1 x]
  have hUY : ∀ y ∈ U, y ∈ I.Y := by
    intro y hy
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1
  have hUZ : ∀ y ∈ U, I.label x+y ∈ I.Z := by
    intro y hy
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).2
    have he' : I.label x+y=z := by
      change z-I.label x=y at he
      rw [← he]
      abel
    simpa [he'] using hz
  have hpair := pair_excess_lower I.Y I.Z U id (fun y => I.label x + y)
    (fun u _ v _ h => h) (fun u _ v _ h => add_left_cancel h)
    hUY hUZ (fun y => b y-b0) (fun z => c z-c0)
    (fun y hy => sub_nonneg.mpr (hb y hy)) (fun z hz => sub_nonneg.mpr (hc z hz))
    (1-(a x+b0+c0)) ?_
  · exact (mul_le_mul_of_nonneg_right (by linarith : (I.Y.card : ℝ)+I.Z.card-Fintype.card G-K≤U.card) hα).trans hpair
  · intro y hy
    have he : f y ∈ I.edges \ F := Finset.mem_sdiff.mpr
      ⟨I.mem_edges (f y) |>.mpr ⟨hx,hUY y hy,hUZ y hy,rfl⟩, (Finset.mem_filter.mp hy).2⟩
    have H := hcover.edge _ he
    dsimp [f] at H
    dsimp
    linarith


private theorem fixedY_bound (I : DenseInstance G C) (F : Finset (Edge G C)) (K : ℝ)
    (hF : DeletedDegreeLE F K) (a : C → ℝ) (b c : G → ℝ)
    (hcover : IsVertexCover (I.edges \ F) a b c)
    {rep : G → C} (hrep : ∀ t ∈ I.support, rep t ∈ I.X ∧ I.label (rep t) = t)
    {y : G} (hy : y ∈ I.Y) (a0 c0 : ℝ)
    (ha : ∀ x ∈ I.X, a0 ≤ a x) (hc : ∀ z ∈ I.Z, c0 ≤ c z)
    (hα : 0 ≤ 1 - (a0 + b y + c0)) :
    ((I.support.card : ℝ) + I.Z.card - Fintype.card G - K) *
        (1 - (a0 + b y + c0)) ≤
      (∑ x ∈ I.X, (a x - a0)) + ∑ z ∈ I.Z, (c z - c0) := by
  classical
  let B := I.Z.image (fun z => z-y)
  let D := I.support ∩ B
  let f : G → Edge G C := fun t => (rep t,y,t+y)
  let U := D.filter (fun t => f t ∉ F)
  have hB : B.card = I.Z.card := Finset.card_image_of_injective _ (fun u v h => by simpa using h)
  have hD : (I.support.card : ℝ) + I.Z.card - Fintype.card G ≤ D.card := by
    change _ ≤ ((I.support∩B).card : ℝ)
    rw [← hB]
    exact card_inter_lower _ _
  have hf : Set.InjOn f (↑D : Set G) := by
    intro u _ v _ h
    exact add_right_cancel (congrArg (fun e : Edge G C => e.2.2) h)
  have hU : (D.card : ℝ) - K ≤ U.card := by
    have h := card_filter_not_mem_lower D f hf F (fun e => e.2.1=y) (by intro t ht; rfl)
    linarith [hF.2.1 y]
  have hUS : ∀ t ∈ U, t ∈ I.support := by
    intro t ht
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp ht).1).1
  have hUZ : ∀ t ∈ U, t+y ∈ I.Z := by
    intro t ht
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ht).1).2
    have he' : t+y=z := by
      change z-y=t at he
      rw [← he]
      abel
    simpa [he'] using hz
  have hp := (representative_inj I hrep).mono (by intro t ht; exact hUS t ht)
  have hpair := pair_excess_lower I.X I.Z U rep (fun t => t+y)
    hp (fun u _ v _ h => add_right_cancel h)
    (fun t ht => (hrep t (hUS t ht)).1) hUZ (fun x => a x-a0) (fun z => c z-c0)
    (fun x hx => sub_nonneg.mpr (ha x hx)) (fun z hz => sub_nonneg.mpr (hc z hz))
    (1-(a0+b y+c0)) ?_
  · exact (mul_le_mul_of_nonneg_right (by linarith : (I.support.card : ℝ)+I.Z.card-Fintype.card G-K≤U.card) hα).trans hpair
  · intro t ht
    have he : f t ∈ I.edges \ F := Finset.mem_sdiff.mpr
      ⟨I.mem_edges (f t) |>.mpr ⟨(hrep t (hUS t ht)).1,hy,hUZ t ht,
        by dsimp [f]; rw [(hrep t (hUS t ht)).2]⟩, (Finset.mem_filter.mp ht).2⟩
    have H := hcover.edge _ he
    dsimp [f] at H
    linarith

private theorem fixedZ_bound (I : DenseInstance G C) (F : Finset (Edge G C)) (K : ℝ)
    (hF : DeletedDegreeLE F K) (a : C → ℝ) (b c : G → ℝ)
    (hcover : IsVertexCover (I.edges \ F) a b c)
    {rep : G → C} (hrep : ∀ t ∈ I.support, rep t ∈ I.X ∧ I.label (rep t) = t)
    {z : G} (hz : z ∈ I.Z) (a0 b0 : ℝ)
    (ha : ∀ x ∈ I.X, a0 ≤ a x) (hb : ∀ y ∈ I.Y, b0 ≤ b y)
    (hα : 0 ≤ 1 - (a0 + b0 + c z)) :
    ((I.support.card : ℝ) + I.Y.card - Fintype.card G - K) *
        (1 - (a0 + b0 + c z)) ≤
      (∑ x ∈ I.X, (a x - a0)) + ∑ y ∈ I.Y, (b y - b0) := by
  classical
  let B := I.Y.image (fun y => z-y)
  let D := I.support ∩ B
  let f : G → Edge G C := fun t => (rep t,z-t,z)
  let U := D.filter (fun t => f t ∉ F)
  have hB : B.card = I.Y.card := Finset.card_image_of_injective _ (fun u v h => by simpa using h)
  have hD : (I.support.card : ℝ) + I.Y.card - Fintype.card G ≤ D.card := by
    change _ ≤ ((I.support∩B).card : ℝ)
    rw [← hB]
    exact card_inter_lower _ _
  have hf : Set.InjOn f (↑D : Set G) := by
    intro u _ v _ h
    have hh := congrArg (fun e : Edge G C => e.2.1) h
    change z-u=z-v at hh
    simpa using hh
  have hU : (D.card : ℝ) - K ≤ U.card := by
    have h := card_filter_not_mem_lower D f hf F (fun e => e.2.2=z) (by intro t ht; rfl)
    linarith [hF.2.2 z]
  have hUS : ∀ t ∈ U, t ∈ I.support := by
    intro t ht
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp ht).1).1
  have hUY : ∀ t ∈ U, z-t ∈ I.Y := by
    intro t ht
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_filter.mp ht).1).2
    have he' : z-t=y := by
      change z-y=t at he
      rw [← he]
      abel
    simpa [he'] using hy
  have hp := (representative_inj I hrep).mono (by intro t ht; exact hUS t ht)
  have hpair := pair_excess_lower I.X I.Y U rep (fun t => z-t)
    hp (fun u _ v _ h => by simpa using h)
    (fun t ht => (hrep t (hUS t ht)).1) hUY (fun x => a x-a0) (fun y => b y-b0)
    (fun x hx => sub_nonneg.mpr (ha x hx)) (fun y hy => sub_nonneg.mpr (hb y hy))
    (1-(a0+b0+c z)) ?_
  · exact (mul_le_mul_of_nonneg_right (by linarith : (I.support.card : ℝ)+I.Y.card-Fintype.card G-K≤U.card) hα).trans hpair
  · intro t ht
    have he : f t ∈ I.edges \ F := Finset.mem_sdiff.mpr
      ⟨I.mem_edges (f t) |>.mpr ⟨(hrep t (hUS t ht)).1,hUY t ht,hz,
        by dsimp [f]; rw [(hrep t (hUS t ht)).2]; abel⟩, (Finset.mem_filter.mp ht).2⟩
    have H := hcover.edge _ he
    dsimp [f] at H
    linarith

/-- Robust fractional-cover inequality for repeated first labels and
arbitrary deleted output values. The budget counts distinct support labels,
not occurrences, and allows a per-vertex edge-deletion budget K. -/
theorem robust_vertexCover (I : DenseInstance G C)
    (hX : I.X.Nonempty) (hXY : I.X.card = I.Y.card) (hYZ : I.Y.card ≤ I.Z.card)
    (F : Finset (Edge G C)) (K : ℝ) (hF : DeletedDegreeLE F K)
    (hbudget : 0 ≤ 2*(I.support.card : ℝ)+2*I.Z.card-3*Fintype.card G-3*K)
    (a : C → ℝ) (b c : G → ℝ) (hcover : IsVertexCover (I.edges \ F) a b c) :
    (I.X.card : ℝ) ≤ I.coverWeight a b c := by
  have hXp := Finset.card_pos.mpr hX
  have hY : I.Y.Nonempty := Finset.card_pos.mp (by omega)
  have hZ : I.Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,ha⟩ := Finset.exists_min_image I.X a hX
  obtain ⟨y,hy,hb⟩ := Finset.exists_min_image I.Y b hY
  obtain ⟨z,hz,hc⟩ := Finset.exists_min_image I.Z c hZ
  let α := a x + b y + c z
  let A := ∑ x' ∈ I.X, (a x' - a x)
  let B := ∑ y' ∈ I.Y, (b y' - b y)
  let D := ∑ z' ∈ I.Z, (c z' - c z)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ hx' => sub_nonneg.mpr (ha _ hx'))
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun _ hy' => sub_nonneg.mpr (hb _ hy'))
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun _ hz' => sub_nonneg.mpr (hc _ hz'))
  have hbase : (I.X.card : ℝ)*α + A+B+D ≤ I.coverWeight a b c := by
    have hh : (I.X.card : ℝ) = I.Y.card := by exact_mod_cast hXY
    have hhz : (I.X.card : ℝ) ≤ I.Z.card := by exact_mod_cast hXY.trans_le hYZ
    have hp := mul_le_mul_of_nonneg_right hhz (hcover.nonnegZ z)
    dsimp [α,A,B,D,DenseInstance.coverWeight]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hh]
    rw [hh] at hp
    linarith
  by_cases hα : 1 ≤ α
  · have hh := mul_le_mul_of_nonneg_left hα (show (0:ℝ) ≤ I.X.card by positivity)
    linarith
  · have hα0 : 0 ≤ 1-α := by linarith
    obtain ⟨rep,hrep⟩ := representative_exists I hX
    have h1 := fixedX_bound I F K hF a b c hcover hx (b y) (c z) hb hc hα0
    have h2 := fixedY_bound I F K hF a b c hcover hrep hy (a x) (c z) ha hc hα0
    have h3 := fixedZ_bound I F K hF a b c hcover hrep hz (a x) (b y) ha hb hα0
    change _*(1-α) ≤ B+D at h1
    change _*(1-α) ≤ A+D at h2
    change _*(1-α) ≤ A+B at h3
    have hh := mul_nonneg hbudget hα0
    have hxy : (I.X.card : ℝ)=I.Y.card := by exact_mod_cast hXY
    nlinarith [hbase]

/-- LP duality plus the preceding robust cover inequality produces a
fractional matching of total weight equal to the number of occurrences. -/
theorem robust_fractionalMatching (I : DenseInstance G C) (hLP : FractionalDuality (G:=G) (C:=C))
    (hX : I.X.Nonempty) (hXY : I.X.card = I.Y.card) (hYZ : I.Y.card ≤ I.Z.card)
    (F : Finset (Edge G C)) (K : ℝ) (hF : DeletedDegreeLE F K)
    (hbudget : 0 ≤ 2*(I.support.card : ℝ)+2*I.Z.card-3*Fintype.card G-3*K) :
    ∃ w, IsFractionalMatching (I.edges \ F) w ∧
      totalWeight (I.edges \ F) w = (I.X.card : ℝ) := by
  let H := I.edges \ F
  have hH : H ⊆ I.edges := Finset.sdiff_subset
  obtain ⟨w,a,b,c,hw,hc,he⟩ := hLP I H hH
  have hlow := robust_vertexCover I hX hXY hYZ F K hF hbudget a b c hc
  have hsum : (∑ x ∈ I.X, degreeX H w x) = totalWeight H w := by
    unfold degreeX totalWeight
    exact Finset.sum_fiberwise_of_maps_to
      (fun e he => (I.mem_edges e |>.mp (hH he)).1) w
  have hu : totalWeight H w ≤ I.X.card := by
    rw [← hsum]
    calc
      _ ≤ ∑ x ∈ I.X, (1:ℝ) := Finset.sum_le_sum (fun x _ => hw.capX x)
      _ = _ := by simp
  exact ⟨w, hw, le_antisymm hu (he.symm ▸ hlow)⟩

end DenseCyclicSums
