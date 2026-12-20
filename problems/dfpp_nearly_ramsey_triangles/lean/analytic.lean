module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

/-! Uniform alternating colourings, two-dimensional simultaneous approximation, and the rational-to-real transfer. -/

@[expose] public section


namespace NearlyRamseyUniform

def Small (x : ℝ) : Prop := 0 < Int.fract x ∧ Int.fract x < 1/2

noncomputable def colour (t : ℤ) (x : ℝ) : Bool := decide (Int.fract ((t:ℝ)*x) < 1/2)

noncomputable def margin (x : ℝ) : ℝ := min (Int.fract x) (1/2-Int.fract x)

noncomputable def radius (t : ℤ) (a b c : ℝ) : ℝ :=
  min (margin ((t:ℝ)*a)) (min (margin ((t:ℝ)*b)) (margin ((t:ℝ)*c))) / (|(t:ℝ)|+1)

private theorem margin_pos {x : ℝ} (h : Small x) : 0 < margin x :=
  lt_min h.1 (sub_pos.mpr h.2)

private theorem small_perturb (t : ℤ) {a d : ℝ} (_A : Small ((t:ℝ)*a))
    (h : |d-a| < margin ((t:ℝ)*a) / (|(t:ℝ)|+1)) : Small ((t:ℝ)*d) := by
  let T : ℝ := t
  have P : 0 < |T|+1 := by positivity
  have K : |T| * |d-a| < margin (T*a) := calc
    _ ≤ (|T|+1) * |d-a| := by
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < _ := by
      rw [mul_comm]
      exact (lt_div_iff₀ P).mp h
  have W : |T*(d-a)| < margin (T*a) := by simpa [abs_mul] using K
  have B := abs_lt.mp W
  have L : margin (T*a) ≤ Int.fract (T*a) := min_le_left _ _
  have U : margin (T*a) ≤ 1/2-Int.fract (T*a) := min_le_right _ _
  have v0 : 0 < Int.fract (T*a)+T*(d-a) := by linarith only [B.1,L]
  have v1 : Int.fract (T*a)+T*(d-a) < 1/2 := by linarith only [B.2,U]
  have E : Int.fract (T*d) = Int.fract (T*a)+T*(d-a) := by
    refine Int.fract_eq_iff.mpr ⟨v0.le,by linarith only [v1],⌊T*a⌋,?_⟩
    rw [Int.fract]
    ring
  change Small (T*d)
  unfold Small
  rw [E]
  exact ⟨v0,v1⟩

private theorem residue_increasing (t : ℤ) (x y : ℝ) (same : colour t x=colour t y)
    (step : Small ((t:ℝ)*(y-x))) :
    Int.fract ((t:ℝ)*x) < Int.fract ((t:ℝ)*y) := by
  let X := Int.fract ((t:ℝ)*x)
  let Y := Int.fract ((t:ℝ)*y)
  have ss : decide (X < (1:ℝ)/2) = decide (Y < (1:ℝ)/2) := same
  have B : -(1:ℝ)/2 < Y-X := by
    by_cases h : X < (1:ℝ)/2
    · have hY : 0 ≤ Y := Int.fract_nonneg _
      linarith
    · have hY : ¬ Y < (1:ℝ)/2 := by
        intro hY
        rw [decide_eq_false h, decide_eq_true hY] at ss
        contradiction
      have hX : X < 1 := Int.fract_lt_one _
      linarith
  by_contra! h
  change Y ≤ X at h
  have E : Int.fract (Y-X) = Int.fract ((t:ℝ)*(y-x)) := by
    dsimp [Y,X]
    rw [Int.fract_fract_sub_fract,mul_sub]
  rcases eq_or_lt_of_le h with eq|lt
  · have C : Int.fract (Y-X)=0 := by rw [eq,sub_self,Int.fract_zero]
    exact (ne_of_gt step.1) (E.symm.trans C)
  · have C : Int.fract (Y-X) = Y-X+1 := by
      rw [← Int.fract_add_one]
      exact Int.fract_eq_self.mpr ⟨by linarith only [B],by linarith only [lt]⟩
    have H := step.2
    rw [← E,C] at H
    linarith only [H,B]

theorem avoids_approximate_explicit (t : ℤ) (a b c : ℝ)
    (A : Small ((t:ℝ)*a)) (B : Small ((t:ℝ)*b)) (C : Small ((t:ℝ)*c)) :
    0 < radius t a b c ∧
    ∀ x y z : ℝ, |y-x-a| < radius t a b c →
      |z-y-b| < radius t a b c → |x+1-z-c| < radius t a b c →
      ¬ (colour t x=colour t y ∧ colour t y=colour t z) := by
  have P : 0 < |(t:ℝ)|+1 := by positivity
  refine ⟨div_pos (lt_min (margin_pos A) (lt_min (margin_pos B) (margin_pos C))) P,?_⟩
  intro x y z hx hy hz col
  have hA := small_perturb t A (lt_of_lt_of_le hx (div_le_div_of_nonneg_right (min_le_left _ _) P.le))
  have hB := small_perturb t B (lt_of_lt_of_le hy (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) P.le))
  have hC := small_perturb t C (lt_of_lt_of_le hz (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) P.le))
  have S : Int.fract ((t:ℝ)*(x+1)) = Int.fract ((t:ℝ)*x) := by
    rw [mul_add,mul_one,Int.fract_add_intCast]
  have SX : colour t (x+1) = colour t x := by simp only [colour,S]
  have J := residue_increasing t x y col.1 hA
  have K := residue_increasing t y z col.2 hB
  have L := residue_increasing t z (x+1) ((col.1.trans col.2).symm.trans SX.symm) hC
  rw [S] at L
  exact (not_lt_of_ge (J.trans K).le) L

end NearlyRamseyUniform


namespace NearlyRamseyLattice

private noncomputable def bin (Q : ℕ) (Qpos : 0 < (Q:ℝ)) (x : ℝ) : Fin Q :=
  ⟨⌊(Q:ℝ)*Int.fract x⌋.toNat, by
    have nonneg : 0 ≤ ⌊(Q:ℝ)*Int.fract x⌋ := Int.floor_nonneg.mpr (mul_nonneg Qpos.le (Int.fract_nonneg x))
    rw [Int.toNat_lt nonneg,Int.floor_lt,Int.cast_natCast]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) Qpos⟩

private theorem close_of_bin_eq {Q : ℕ} (Qpos : 0 < (Q:ℝ)) {x y : ℝ}
    (h : bin Q Qpos x = bin Q Qpos y) : |Int.fract x-Int.fract y| < 1/(Q:ℝ) := by
  let X := (Q:ℝ)*Int.fract x
  let Y := (Q:ℝ)*Int.fract y
  have E : ⌊X⌋.toNat = ⌊Y⌋.toNat := congrArg Fin.val h
  have Xn : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr (mul_nonneg Qpos.le (Int.fract_nonneg _))
  have Yn : 0 ≤ ⌊Y⌋ := Int.floor_nonneg.mpr (mul_nonneg Qpos.le (Int.fract_nonneg _))
  have F : ⌊X⌋ = ⌊Y⌋ := by
    have ee := congrArg (fun n : ℕ => (n:ℤ)) E
    rwa [Int.toNat_of_nonneg Xn,Int.toNat_of_nonneg Yn] at ee
  have xl := Int.floor_le X
  have yl := Int.floor_le Y
  have xu := Int.lt_floor_add_one X
  have yu := Int.lt_floor_add_one Y
  rw [F] at xl xu
  apply (lt_div_iff₀ Qpos).2
  rw [← abs_of_pos Qpos, ← abs_mul, sub_mul, mul_comm (Int.fract x), mul_comm (Int.fract y)]
  change |X-Y|<1
  exact abs_lt.mpr ⟨by linarith only [xl,yu],by linarith only [yl,xu]⟩

theorem simultaneous_approx (a b δ : ℝ) (δpos : 0 < δ) :
    ∃ (q : ℕ) (A B : ℤ), 0 < q ∧ |(q:ℝ)*a-A|<δ ∧ |(q:ℝ)*b-B|<δ := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/δ)
  have Qpos : 0 < (Q:ℝ) := (div_pos (by norm_num) δpos).trans hQ
  have e : 1/(Q:ℝ) < δ := by
    apply (div_lt_iff₀ Qpos).2
    have hh := (div_lt_iff₀ δpos).1 hQ
    simpa only [mul_comm] using hh
  let f (i : Fin (Q*Q+1)) := (bin Q Qpos ((i.val:ℝ)*a),bin Q Qpos ((i.val:ℝ)*b))
  obtain ⟨i,j,d,E⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have from_sorted (i j : Fin (Q*Q+1)) (h : i < j) (E : f i = f j) :
      ∃ (q : ℕ) (A B : ℤ), 0 < q ∧ |(q:ℝ)*a-A|<δ ∧ |(q:ℝ)*b-B|<δ := by
    have h' : i.val < j.val := h
    let q := j.val-i.val
    refine ⟨q,⌊(j.val:ℝ)*a⌋-⌊(i.val:ℝ)*a⌋,⌊(j.val:ℝ)*b⌋-⌊(i.val:ℝ)*b⌋,Nat.sub_pos_of_lt h',?_,?_⟩
    · have R := (close_of_bin_eq Qpos (congrArg Prod.fst E.symm)).trans e
      convert R using 1
      congr 1
      dsimp [q]
      rw [Nat.cast_sub h'.le,Int.cast_sub,Int.fract,Int.fract]
      ring
    · have R := (close_of_bin_eq Qpos (congrArg Prod.snd E.symm)).trans e
      convert R using 1
      congr 1
      dsimp [q]
      rw [Nat.cast_sub h'.le,Int.cast_sub,Int.fract,Int.fract]
      ring
  rcases lt_or_gt_of_ne d with lt|lt
  · exact from_sorted i j lt E
  · exact from_sorted j i lt E.symm

end NearlyRamseyLattice


namespace NearlyRamseyLattice
open NearlyRamseyUniform

def ListedPair (a b : ℝ) : Prop :=
  a+b=1/2 ∨ (a=1/7 ∧ b=2/7) ∨ (a=1/8 ∧ b=2/8) ∨
    (a=1/12 ∧ b=2/12) ∨ (a=2/12 ∧ b=3/12)

def Safe (x y : ℝ) : Prop :=
  x < 1/2-1/10000 ∧ y < 1/2-1/10000 ∧ 1/2+2/10000 < x+y

def RationalSafety : Prop :=
  ∀ (q : ℕ) (A B : ℤ), 0 < q →
    0 < (A:ℝ)/q → (A:ℝ)/q ≤ (B:ℝ)/q →
    (B:ℝ)/q ≤ 1 - (A:ℝ)/q - (B:ℝ)/q →
    ¬ListedPair ((A:ℝ)/q) ((B:ℝ)/q) →
    ∃ (t i j : ℤ), 0 ≤ t ∧ t < q ∧ Safe ((i:ℝ)+(t:ℝ)*((A:ℝ)/q)) ((j:ℝ)+(t:ℝ)*((B:ℝ)/q))

private theorem away_pair {a b x y : ℝ} (h : ¬ (a=x ∧ b=y)) :
    0 < |a-x|+|b-y| := by
  by_contra! h'
  have A : |a-x|=0 := by linarith [abs_nonneg (a-x),abs_nonneg (b-y)]
  have B : |b-y|=0 := by linarith [abs_nonneg (a-x),abs_nonneg (b-y)]
  exact h ⟨sub_eq_zero.mp (abs_eq_zero.mp A),sub_eq_zero.mp (abs_eq_zero.mp B)⟩

private theorem fixed_not_listed {a b : ℝ} (N : ¬ListedPair a b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10000 ∧
      ∀ a' b' : ℝ, |a'-a|<δ → |b'-b|<δ → ¬ListedPair a' b' := by
  have H0 : 0 < |a+b-1/2| := abs_pos.mpr (sub_ne_zero.mpr (fun x => N (Or.inl x)))
  have H1 := away_pair (fun x : a=1/7 ∧ b=2/7 => N (Or.inr (Or.inl x)))
  have H2 := away_pair (fun x : a=1/8 ∧ b=2/8 => N (Or.inr (Or.inr (Or.inl x))))
  have H3 := away_pair (fun x : a=1/12 ∧ b=2/12 => N (Or.inr (Or.inr (Or.inr (Or.inl x)))))
  have H4 := away_pair (fun x : a=2/12 ∧ b=3/12 => N (Or.inr (Or.inr (Or.inr (Or.inr x)))))
  let v : ℝ := min (3/10000) (min (|a+b-1/2|) (min (|a-1/7|+|b-2/7|)
                  (min (|a-1/8|+|b-2/8|) (min (|a-1/12|+|b-2/12|) (|a-2/12|+|b-3/12|)))))
  have v0 : 0 < v := lt_min (by norm_num) (lt_min H0 (lt_min H1 (lt_min H2 (lt_min H3 H4))))
  have U : v ≤ 3/10000 := min_le_left _ _
  refine ⟨v/3,by linarith only [v0],by linarith only [U],?_⟩
  intro a' b' ha hb H
  have allv : v ≤ |a+b-1/2| ∧ v ≤ |a-1/7|+|b-2/7| ∧ v ≤ |a-1/8|+|b-2/8| ∧
      v ≤ |a-1/12|+|b-2/12| ∧ v ≤ |a-2/12|+|b-3/12| := by
    have f0 : v ≤ min (|a+b-1/2|) (min (|a-1/7|+|b-2/7|)
                  (min (|a-1/8|+|b-2/8|) (min (|a-1/12|+|b-2/12|) (|a-2/12|+|b-3/12|)))) :=
      min_le_right _ _
    have f1 := f0.trans (min_le_right _ _)
    have f2 := f1.trans (min_le_right _ _)
    have f3 := f2.trans (min_le_right _ _)
    have f4 := f3.trans (min_le_right _ _)
    exact ⟨f0.trans (min_le_left _ _),f1.trans (min_le_left _ _),f2.trans (min_le_left _ _),
      f3.trans (min_le_left _ _),f4⟩
  rcases H with z|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have E : |a+b-1/2| = |(a-a')+(b-b')| := by congr 1; linarith only [z]
    have K := abs_add_le (a-a') (b-b')
    rw [abs_sub_comm a a',abs_sub_comm b b'] at K
    rw [E] at allv
    linarith only [allv.1,K,ha,hb,v0]
  · rw [abs_sub_comm] at ha hb
    linarith only [allv.2.1,ha,hb,v0]
  · rw [abs_sub_comm] at ha hb
    linarith only [allv.2.2.1,ha,hb,v0]
  · rw [abs_sub_comm] at ha hb
    linarith only [allv.2.2.2.1,ha,hb,v0]
  · rw [abs_sub_comm] at ha hb
    linarith only [allv.2.2.2.2,ha,hb,v0]

theorem avoiding_multiplier_of_rational (RS : RationalSafety) (a b : ℝ)
    (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ 1-a-b) (N : ¬ListedPair a b) :
    ∃ t : ℤ, NearlyRamseyUniform.Small ((t:ℝ)*a) ∧ NearlyRamseyUniform.Small ((t:ℝ)*b) ∧ NearlyRamseyUniform.Small ((t:ℝ)*(1-a-b)) := by
  obtain ⟨δ,pδ,uδ,closed⟩ := fixed_not_listed N
  let δ' := min δ (a/2)
  have pδ' : 0 < δ' := lt_min pδ (by linarith only [pa])
  obtain ⟨q,A,B,hq,EA,EB⟩ := simultaneous_approx a b δ' pδ'
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have qone : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have εa : |a-(A:ℝ)/q|<δ'/(q:ℝ) := by
    apply (lt_div_iff₀ qpos).mpr
    calc
      _ = |(a-(A:ℝ)/q)*(q:ℝ)| := by rw [abs_mul,abs_of_pos qpos]
      _ = |(q:ℝ)*a-A| := by rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt qpos),mul_comm a]
      _ < _ := EA
  have εb : |b-(B:ℝ)/q|<δ'/(q:ℝ) := by
    apply (lt_div_iff₀ qpos).mpr
    calc
      _ = |(b-(B:ℝ)/q)*(q:ℝ)| := by rw [abs_mul,abs_of_pos qpos]
      _ = |(q:ℝ)*b-B| := by rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt qpos),mul_comm b]
      _ < _ := EB
  have δ'le : δ'/(q:ℝ) ≤ δ' := (div_le_iff₀ qpos).mpr (by nlinarith only [pδ',qone])
  have δld : δ'≤δ := min_le_left _ _
  have δla : δ'≤a/2 := min_le_right _ _
  have dsmall : δ'≤1/10000 := δld.trans uδ
  have Ar : 0 < (A:ℝ)/q := by linarith only [(abs_lt.mp (εa.trans_le δ'le)).2,δla,pa]
  have AB : A ≤ B := by
    by_contra! h
    have H : B+1 ≤ A := by omega
    have HR : (B:ℝ)+1 ≤ (A:ℝ) := by exact_mod_cast H
    have Hq : (q:ℝ)*a ≤ (q:ℝ)*b := mul_le_mul_of_nonneg_left hab qpos.le
    linarith only [HR,Hq,(abs_lt.mp EA).1,(abs_lt.mp EB).2,dsmall]
  have BC : B ≤ (q:ℤ)-A-B := by
    by_contra! h
    have H : (q:ℤ)-A-B+1 ≤ B := by omega
    have HR : (q:ℝ)-A-B+1 ≤ (B:ℝ) := by exact_mod_cast H
    have Hq := mul_le_mul_of_nonneg_left hbc qpos.le
    linarith only [HR,Hq,(abs_lt.mp EA).1,(abs_lt.mp EB).1,dsmall,
      show (q:ℝ)*(1-a-b)=(q:ℝ)-(q:ℝ)*a-(q:ℝ)*b by ring]
  have abr : (A:ℝ)/q ≤ (B:ℝ)/q := div_le_div_of_nonneg_right (by exact_mod_cast AB) qpos.le
  have bcr : (B:ℝ)/q ≤ 1-(A:ℝ)/q-(B:ℝ)/q := by
    apply (div_le_iff₀ qpos).mpr
    have BC' : (B:ℝ) ≤ (q:ℝ)-A-B := by exact_mod_cast BC
    rw [sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt qpos),div_mul_cancel₀ _ (ne_of_gt qpos)]
    exact BC'
  have Nr := closed ((A:ℝ)/q) ((B:ℝ)/q)
    (by rw [abs_sub_comm]; exact (εa.trans_le δ'le).trans_le δld)
    (by rw [abs_sub_comm]; exact (εb.trans_le δ'le).trans_le δld)
  obtain ⟨t,i,j,ht,Tq,H⟩ := RS q A B hq Ar abr bcr Nr
  have t0 : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have tq : (t:ℝ) ≤ q := by exact_mod_cast Tq.le
  let x := (i:ℝ)+(t:ℝ)*a
  let y := (j:ℝ)+(t:ℝ)*b
  let X := (i:ℝ)+(t:ℝ)*((A:ℝ)/q)
  let Y := (j:ℝ)+(t:ℝ)*((B:ℝ)/q)
  have prox (s : ℝ) (M I : ℤ) (e : |s-(M:ℝ)/q|<δ'/(q:ℝ)) :
      |((I:ℝ)+(t:ℝ)*s) - ((I:ℝ)+(t:ℝ)*((M:ℝ)/q))|<δ' := by
    rw [show (I:ℝ)+(t:ℝ)*s - ((I:ℝ)+(t:ℝ)*((M:ℝ)/q))=(t:ℝ)*(s-(M:ℝ)/q) by ring,
      abs_mul,abs_of_nonneg t0]
    exact (mul_le_mul_of_nonneg_right tq (abs_nonneg _)).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ qpos).mp e)
  have dx : |x-X|<δ' := prox a A i εa
  have dy : |y-Y|<δ' := prox b B j εb
  change Safe X Y at H
  obtain ⟨hX,hY,hXY⟩ := H
  have hx : x < 1/2 := by linarith only [hX,(abs_lt.mp dx).2,dsmall]
  have hy : y < 1/2 := by linarith only [hY,(abs_lt.mp dy).2,dsmall]
  have hxy : 1/2 < x+y := by linarith only [hXY,(abs_lt.mp dx).1,(abs_lt.mp dy).1,dsmall]
  have h1 : Int.fract ((t:ℝ)*a)=x := Int.fract_eq_iff.mpr ⟨by linarith only [hy,hxy],by linarith only [hx],-i,by dsimp [x]; push_cast; ring⟩
  have h2 : Int.fract ((t:ℝ)*b)=y := Int.fract_eq_iff.mpr ⟨by linarith only [hx,hxy],by linarith only [hy],-j,by dsimp [y]; push_cast; ring⟩
  have h3 : Int.fract ((t:ℝ)*(1-a-b))=1-x-y := Int.fract_eq_iff.mpr
    ⟨by linarith only [hx,hy],by linarith only [hxy],t+i+j-1,by dsimp [x,y]; push_cast; ring⟩
  refine ⟨t,?_,?_,?_⟩ <;> unfold NearlyRamseyUniform.Small
  · rw [h1]; exact ⟨by linarith only [hy,hxy],hx⟩
  · rw [h2]; exact ⟨by linarith only [hx,hxy],hy⟩
  · rw [h3]; exact ⟨by linarith only [hx,hy],by linarith only [hxy]⟩

end NearlyRamseyLattice
