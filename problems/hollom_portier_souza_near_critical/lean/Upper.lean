module
public import problems.hollom_portier_souza_near_critical.lean.Binomial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

open Finset
namespace RLOUpper

noncomputable def signed (N j : ℕ) : ℝ := 2*(j:ℝ)-(N:ℝ)

noncomputable def hor (k i j : ℕ) : ℝ :=
  Real.sqrt (1-1/(k:ℝ)) * (signed k i + signed (k+1) j)

noncomputable def vert (k L i j l : ℕ) : ℝ :=
  (signed k i - signed (k+1) j)/Real.sqrt (k:ℝ) + signed L l

def good (k L : ℕ) (δ:ℝ) (i j l:ℕ) : Prop :=
  (hor k i j)^2 + (vert k L i j l)^2 ≤ (1+δ)^2

noncomputable def radius (k:ℕ) (δ:ℝ) : ℝ := Real.sqrt (2*δ+δ^2+1/(k:ℝ))

noncomputable def upperMass (k L : ℕ) (δ : ℝ) : ℝ := by
  classical
  exact ∑ l ∈ range (L+1), ∑ i ∈ range (k+1), ∑ j ∈ range (k+2),
    if good k L δ i j l then binomMass k i * binomMass (k+1) j * binomMass L l else 0

theorem geometry_good {k L i j l : ℕ} {δ:ℝ}
    (hk:4≤k) (hd:0≤δ) (hd':δ≤1/4) (hg:good k L δ i j l) :
    (signed k i + signed (k+1) j = 1 ∨ signed k i + signed (k+1) j = -1) ∧
    |vert k L i j l| ≤ radius k δ := by
  have hk' : (4:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have hm : 1/(k:ℝ)≤1/4 := by
    apply (div_le_div_iff₀ kp (by norm_num)).2
    simpa using hk'
  have ha : 0≤1-1/(k:ℝ) := by linarith
  unfold good hor at hg
  rw [mul_pow,Real.sq_sqrt ha] at hg
  have hh : (3/4:ℝ)*(signed k i + signed (k+1) j)^2 ≤ (1+δ)^2 := by
    have h := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-1/(k:ℝ) by linarith)
      (sq_nonneg (signed k i + signed (k+1) j))
    nlinarith [sq_nonneg (vert k L i j l)]
  have hrad : (1+δ)^2≤(5/4:ℝ)^2 := by nlinarith
  have hl : -3 < signed k i + signed (k+1) j := by
    by_contra! h
    nlinarith [sq_nonneg (signed k i + signed (k+1) j + 3)]
  have hu : signed k i + signed (k+1) j < 3 := by
    by_contra! h
    nlinarith [sq_nonneg (signed k i + signed (k+1) j - 3)]
  have hsign : signed k i + signed (k+1) j = 1 ∨ signed k i + signed (k+1) j = -1 := by
    have hsum : signed k i + signed (k+1) j = 2*((i+j:ℕ):ℝ)-2*(k:ℝ)-1 := by
      unfold signed
      push_cast
      ring
    rw [hsum] at hl hu ⊢
    have hl' : 2*k ≤ 2*(i+j) := by
      have hh' : (2*(k:ℝ)-2:ℝ) < 2*((i+j:ℕ):ℝ) := by linarith
      have hh'' : (2*(k:ℤ)-2:ℤ) < 2*((i+j:ℕ):ℤ) := by exact_mod_cast hh'
      omega
    have hu' : 2*(i+j) < 2*k+4 := by
      have hh' : 2*((i+j:ℕ):ℝ) < 2*(k:ℝ)+4 := by linarith
      exact_mod_cast hh'
    have hcases : i+j=k ∨ i+j=k+1 := by omega
    rcases hcases with h | h <;> rw [h] <;> push_cast <;> ring_nf <;> simp
  have hsq : (signed k i + signed (k+1) j)^2=1 := by
    rcases hsign with h | h <;> rw [h] <;> norm_num
  rw [hsq,mul_one] at hg
  refine ⟨hsign,?_⟩
  have hp : 0≤2*δ+δ^2+1/(k:ℝ) := by positivity
  have hs : (radius k δ)^2=2*δ+δ^2+1/(k:ℝ) := Real.sq_sqrt hp
  have hdiff : (vert k L i j l)^2≤(radius k δ)^2 := by nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs])

theorem radius_lt_one {k:ℕ} {δ:ℝ} (hk:4≤k) (hd:0≤δ) (hd':δ≤1/4) :
    radius k δ < 1 := by
  have hk' : (4:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have hm : 1/(k:ℝ)≤1/4 := by
    apply (div_le_div_iff₀ kp (by norm_num)).2
    simpa using hk'
  unfold radius
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2
  nlinarith

noncomputable def pairSet (k L:ℕ) (δ:ℝ) (l:ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact ((range (k+1)).product (range (k+2))).filter fun ij => good k L δ ij.1 ij.2 l

noncomputable def pairH (k L:ℕ) (δ:ℝ) (l:ℕ) (h:ℝ) : Finset (ℕ×ℕ) := by
  classical
  exact (pairSet k L δ l).filter fun ij => signed k ij.1+signed (k+1) ij.2=h

theorem pairSet_mem {k L i j l:ℕ} {δ:ℝ} :
    (i,j) ∈ pairSet k L δ l ↔ i≤k ∧ j≤k+1 ∧ good k L δ i j l := by
  classical
  simp [pairSet, Nat.lt_succ_iff, and_assoc]

theorem pairH_mem {k L i j l:ℕ} {δ h:ℝ} :
    (i,j)∈pairH k L δ l h ↔ (i,j)∈pairSet k L δ l ∧
      signed k i+signed (k+1) j=h := by classical simp [pairH]

theorem pairH_card {k L l:ℕ} {δ h:ℝ}
    (hk:4≤k) (hd:0≤δ) (hd':δ≤1/4) :
    ((pairH k L δ l h).card:ℝ) ≤ radius k δ * Real.sqrt (k:ℝ)/2+1 := by
  classical
  let S := pairH k L δ l h
  let A := S.image Prod.fst
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hb : 0<Real.sqrt (k:ℝ) := Real.sqrt_pos.2 hk'
  have hCard : A.card=S.card := by
    apply Finset.card_image_iff.mpr
    intro x hx y hy he
    rcases x with ⟨i,j⟩
    rcases y with ⟨i',j'⟩
    simp only [Prod.mk.injEq] at ⊢
    change i=i' at he
    subst i'
    have ha := (pairH_mem.mp hx).2
    have ha' := (pairH_mem.mp hy).2
    unfold signed at ha ha'
    have hj : (j:ℝ)=j' := by linarith
    have hj' : j=j' := by exact_mod_cast hj
    exact ⟨rfl,hj'⟩
  have hcount := lattice_count A (-(radius k δ)) (radius k δ)
    (4/Real.sqrt (k:ℝ)) (signed L l-(2*(k:ℝ)+h)/Real.sqrt (k:ℝ))
    (by positivity) (by have hr := Real.sqrt_nonneg (2*δ+δ^2+1/(k:ℝ)); unfold radius; linarith) (by
      intro i hi
      obtain ⟨⟨i',j⟩,hmem,he⟩ := Finset.mem_image.mp hi
      change i'=i at he
      subst i'
      have hs := pairH_mem.mp hmem
      have hg := (pairSet_mem.mp hs.1).2.2
      have hv := (geometry_good hk hd hd' hg).2
      have hh := hs.2
      have heq : vert k L i j l = (4/Real.sqrt (k:ℝ))*(i:ℝ)+
        (signed L l-(2*(k:ℝ)+h)/Real.sqrt (k:ℝ)) := by
        unfold vert
        have hx : signed k i-signed (k+1) j=4*(i:ℝ)-2*(k:ℝ)-h := by
          unfold signed at *
          linarith
        rw [hx]
        ring
      rw [heq] at hv
      exact abs_le.mp hv)
  rw [hCard] at hcount
  convert hcount using 1
  field_simp
  ring

theorem pairSet_card {k L l:ℕ} {δ:ℝ}
    (hk:4≤k) (hd:0≤δ) (hd':δ≤1/4) :
    ((pairSet k L δ l).card:ℝ) ≤ radius k δ * Real.sqrt (k:ℝ)+2 := by
  classical
  have hu : pairSet k L δ l ⊆ pairH k L δ l 1 ∪ pairH k L δ l (-1) := by
    intro ⟨i,j⟩ hij
    rcases (geometry_good hk hd hd' (pairSet_mem.mp hij).2.2).1 with h | h
    · exact Finset.mem_union.mpr (Or.inl (pairH_mem.mpr ⟨hij,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (pairH_mem.mpr ⟨hij,h⟩))
  have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have hc' : ((pairSet k L δ l).card:ℝ)≤
    ((pairH k L δ l 1).card:ℝ)+((pairH k L δ l (-1)).card:ℝ) := by exact_mod_cast hc
  linarith [pairH_card (L:=L) (l:=l) (h:=1) hk hd hd',
    pairH_card (L:=L) (l:=l) (h:=-1) hk hd hd']

theorem tail_good {k L i j l:ℕ} {δ:ℝ} (hk:4≤k) (hd:0≤δ)
    (hd':δ≤1/4) (hg:good k L δ i j l) :
    binomMass k i ≤ 6/Real.sqrt (k:ℝ) * Real.exp (-(signed L l)^2/32) := by
  let b := Real.sqrt (k:ℝ)
  let s := signed k i
  let t := signed L l
  let h := signed k i+signed (k+1) j
  have hk' : (4:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := by linarith
  have hb : 0<b := Real.sqrt_pos.2 kp
  have hbb : b^2=(k:ℝ) := Real.sq_sqrt (le_of_lt kp)
  have hb2 : 2≤b := by nlinarith
  have hh : |h|=1 := by
    rcases (geometry_good hk hd hd' hg).1 with h' | h'
    · change h=1 at h'
      rw [h']; norm_num
    · change h=-1 at h'
      rw [h']; norm_num
  have hv : |vert k L i j l|≤1 :=
    (geometry_good hk hd hd' hg).2.trans (radius_lt_one hk hd hd').le
  have hveq : vert k L i j l = (2*s-h)/b+t := by
    unfold vert b s h t
    ring
  have ht : |t|≤2*|s|/b+2 := by
    have hte : t=vert k L i j l-(2*s-h)/b := by rw [hveq]; ring
    have hhh : |(2*s-h)/b| ≤ (2*|s|+1)/b := by
      rw [abs_div,abs_of_pos hb]
      apply div_le_div_of_nonneg_right _ (le_of_lt hb)
      calc
        |2*s-h|≤|2*s|+|h| := abs_sub _ _
        _=2*|s|+1 := by rw [hh,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have hb1 : 1/b≤1 := by
      apply (div_le_iff₀ hb).2
      linarith
    calc
      |t|=|vert k L i j l-(2*s-h)/b| := congrArg abs hte
      _≤ |vert k L i j l|+|(2*s-h)/b| := abs_sub _ _
      _≤ 1+(2*|s|+1)/b := add_le_add hv hhh
      _≤2*|s|/b+2 := by rw [add_div]; linarith
  have ht2 : t^2≤8*(s^2/(k:ℝ))+8 := by
    have haux : (|t|)^2 ≤ (2*|s|/b+2)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 ht
    rw [sq_abs] at haux
    have haux2 : (2*|s|/b+2)^2≤2*(2*|s|/b)^2+8 := by nlinarith [sq_nonneg (2*|s|/b-2)]
    apply haux.trans (haux2.trans_eq ?_)
    rw [div_pow,hbb,mul_pow,sq_abs]
    ring
  have hE : (1-s^2)/(4*(k:ℝ)) ≤ 1-t^2/32 := by
    have hm : 1/(k:ℝ)≤1/4 := by
      apply (div_le_div_iff₀ kp (by norm_num)).2
      simpa using hk'
    rw [show (1-s^2)/(4*(k:ℝ))=(1/(k:ℝ)-s^2/(k:ℝ))/4 by ring]
    linarith
  have hm := binomMass_le k i (by omega)
  change binomMass k i ≤ 6/b * Real.exp (-t^2/32)
  calc
    _ ≤ 2/b * Real.exp ((1-s^2)/(4*(k:ℝ))) := hm
    _ ≤ 2/b * Real.exp (1-t^2/32) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by positivity)
    _ = (2/b*Real.exp 1)*Real.exp (-t^2/32) := by
      rw [show 1-t^2/32=1+(-t^2/32) by ring,Real.exp_add]
      ring
    _ ≤ 6/b*Real.exp (-t^2/32) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      calc
        2/b*Real.exp 1 ≤ 2/b*3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by positivity)
        _=6/b := by ring


theorem gaussian_half (m:ℕ) :
    (∑ j ∈ range m, Real.exp (-(j:ℝ)^2/8)) ≤ 9 := by
  have hq : Real.exp (-(1:ℝ)/8) ≤ (8/9:ℝ) := by
    have h := Real.add_one_le_exp (1/8:ℝ)
    have h' : (9/8:ℝ) ≤ Real.exp (1/8) := by linarith
    have hp := Real.exp_pos (1/8:ℝ)
    rw [show -(1:ℝ)/8=-(1/8:ℝ) by ring,Real.exp_neg]
    rw [←one_div]
    apply (div_le_iff₀ hp).2
    linarith
  calc
    _ ≤ ∑ j ∈ range m, (8/9:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjs : (j:ℝ) ≤ (j:ℝ)^2 := by
        exact_mod_cast (show j≤j^2 by nlinarith)
      calc
        _ ≤ Real.exp (-(j:ℝ)/8) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(1:ℝ)/8))^j := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ (8/9:ℝ)^j := pow_le_pow_left₀ (Real.exp_nonneg _) hq _
    _ ≤ 9 := by
      have h := geom_sum_mul_of_le_one (show (8/9:ℝ)≤1 by norm_num) m
      have hn : 0≤(8/9:ℝ)^m := by positivity
      linarith

theorem gaussian_sum (m:ℕ) :
    (∑ l ∈ range (2*m+1), Real.exp (-(signed (2*m) l)^2/32)) ≤ 18 := by
  let f : ℕ→ℝ := fun l => Real.exp (-(signed (2*m) l)^2/32)
  change (∑ l ∈ range (2*m+1), f l) ≤ 18
  rw [show 2*m+1=(m+1)+m by omega,sum_range_add]
  have h₁ : (∑ l ∈ range (m+1), f l) ≤ 9 := by
    rw [← sum_range_reflect f (m+1)]
    calc
      _ = ∑ l ∈ range (m+1), Real.exp (-(l:ℝ)^2/8) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' : l≤m := by simpa [Nat.lt_succ_iff] using hl
        simp only [f,signed,Nat.add_sub_cancel]
        rw [Nat.cast_sub hl']
        push_cast
        congr 1
        ring
      _ ≤ 9 := gaussian_half _
  have h₂ : (∑ l ∈ range m, f ((m+1)+l)) ≤ 9 := by
    calc
      _ = ∑ l ∈ range m, Real.exp (-((l:ℝ)+1)^2/8) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [f,signed]
        push_cast
        congr 1
        ring
      _ ≤ ∑ l ∈ range m, Real.exp (-(l:ℝ)^2/8) := by
        apply Finset.sum_le_sum
        intro l hl
        apply Real.exp_le_exp.mpr
        nlinarith [show 0≤(l:ℝ) by positivity]
      _ ≤ 9 := gaussian_half _
  linarith

theorem upperMass_le {k L:ℕ} {δ:ℝ} (hk:4≤k) (hL:k≤L)
    (he : Even L) (hd:0≤δ) (hd':δ≤1/4) :
    upperMass k L δ ≤ 864*(radius k δ+1/Real.sqrt (k:ℝ))/(k:ℝ) := by
  classical
  let b := Real.sqrt (k:ℝ)
  let r := radius k δ
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have Lp : 0<L := by omega
  have hb : 0<b := Real.sqrt_pos.2 kp
  have hbb : b^2=(k:ℝ) := Real.sq_sqrt kp.le
  have hr : 0≤r := Real.sqrt_nonneg _
  have hbound : ∀ l:ℕ,
      (∑ i ∈ range (k+1), ∑ j ∈ range (k+2),
        if good k L δ i j l then binomMass k i * binomMass (k+1) j * binomMass L l else 0)
      ≤ (r*b+2)*(24/b^3)*Real.exp (-(signed L l)^2/32) := by
    intro l
    have heq : (∑ i ∈ range (k+1), ∑ j ∈ range (k+2),
        if good k L δ i j l then binomMass k i * binomMass (k+1) j * binomMass L l else 0) =
      ∑ ij ∈ pairSet k L δ l, binomMass k ij.1 * binomMass (k+1) ij.2 * binomMass L l := by
      unfold pairSet
      rw [Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
    rw [heq]
    have hU (N j:ℕ) (hN:k≤N) : binomMass N j≤2/b := by
      have hc : (k:ℝ)≤N := by exact_mod_cast hN
      apply (binomMass_uniform N j (by omega)).trans
      apply div_le_div_of_nonneg_left (by norm_num) hb
      exact Real.sqrt_le_sqrt hc
    have hcard : ((pairSet k L δ l).card:ℝ)≤r*b+2 := pairSet_card hk hd hd'
    have hpoint : ∀ ij∈pairSet k L δ l,
        binomMass k ij.1 * binomMass (k+1) ij.2 * binomMass L l ≤
          24/b^3*Real.exp (-(signed L l)^2/32) := by
      intro ⟨i,j⟩ hij
      have ht := tail_good hk hd hd' (pairSet_mem.mp hij).2.2
      have hu := hU (k+1) j (by omega)
      have hv := hU L l hL
      calc
        _≤ (6/b*Real.exp (-(signed L l)^2/32))*(2/b)*(2/b) := by
          apply mul_le_mul _ hv (binomMass_nonneg _ _) (by positivity)
          exact mul_le_mul ht hu (binomMass_nonneg _ _) (by positivity)
        _=24/b^3*Real.exp (-(signed L l)^2/32) := by ring
    calc
      _ ≤ ∑ _ij ∈ pairSet k L δ l, 24/b^3*Real.exp (-(signed L l)^2/32) :=
        Finset.sum_le_sum hpoint
      _ = ((pairSet k L δ l).card:ℝ)*(24/b^3*Real.exp (-(signed L l)^2/32)) := by simp
      _ ≤ (r*b+2)*(24/b^3*Real.exp (-(signed L l)^2/32)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  have hS : (∑ l ∈ range (L+1), Real.exp (-(signed L l)^2/32)) ≤ 18 := by
    obtain ⟨m,hm⟩ := he
    rw [hm,← two_mul m]
    exact gaussian_sum _
  calc
    upperMass k L δ ≤ ∑ l ∈ range (L+1), (r*b+2)*(24/b^3)*Real.exp (-(signed L l)^2/32) :=
      Finset.sum_le_sum (fun l _=>hbound l)
    _ = (r*b+2)*(24/b^3)*(∑ l ∈ range (L+1), Real.exp (-(signed L l)^2/32)) := by
      rw [Finset.mul_sum]
    _ ≤ (r*b+2)*(24/b^3)*18 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 432*(r+2/b)/(k:ℝ) := by rw [← hbb]; field_simp; ring
    _ ≤ 864*(r+1/b)/(k:ℝ) := by
      apply (div_le_div_iff_of_pos_right kp).2
      rw [show 2/b=2*(1/b) by ring]
      linarith

#print axioms upperMass_le

end RLOUpper
