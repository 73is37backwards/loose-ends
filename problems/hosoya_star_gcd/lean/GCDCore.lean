module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Hosoya

/-- The nonnegative greatest common divisor of three integers. -/
def gcd3 (x y z : ℤ) : ℕ := Int.gcd (Int.gcd x y : ℤ) z

theorem gcd3_scale (d : ℕ) (x y z : ℤ) :
    gcd3 ((d : ℤ)*x) ((d : ℤ)*y) ((d : ℤ)*z) = d*gcd3 x y z := by
  unfold gcd3
  rw [Int.gcd_mul_left]
  simp only [Int.natAbs_natCast, Nat.cast_mul]
  rw [Int.gcd_mul_left, Int.natAbs_natCast]

theorem dvd_gcd3_iff {d : ℕ} {x y z : ℤ} :
    d ∣ gcd3 x y z ↔ (d : ℤ) ∣ x ∧ (d : ℤ) ∣ y ∧ (d : ℤ) ∣ z := by
  simp only [gcd3, Int.dvd_gcd_iff, Int.dvd_coe_gcd_iff, and_assoc]

theorem gcd3_swap_outer (x y z : ℤ) : gcd3 x y z = gcd3 z y x := by
  apply Nat.dvd_antisymm
  · rw [dvd_gcd3_iff]
    have h := (dvd_gcd3_iff.mp (dvd_refl (gcd3 x y z)))
    exact ⟨h.2.2, h.2.1, h.1⟩
  · rw [dvd_gcd3_iff]
    have h := (dvd_gcd3_iff.mp (dvd_refl (gcd3 z y x)))
    exact ⟨h.2.2, h.2.1, h.1⟩

private theorem common_factor_cancel {d a b c : ℤ}
    (hbc : IsCoprime b c) (hb : d ∣ a*b) (hc : d ∣ a*c) : d ∣ a := by
  obtain ⟨x, y, hxy⟩ := hbc
  have heq : x*(a*b) + y*(a*c) = a := by
    calc
      _ = a*(x*b+y*c) := by ring
      _ = a := by rw [hxy, mul_one]
  rw [← heq]
  exact dvd_add (hb.mul_left x) (hc.mul_left y)

theorem triangle_divisors {a b c u v w d : ℤ}
    (hab : IsCoprime a b) (hbc : IsCoprime b c)
    (huv : IsCoprime u v) (hvw : IsCoprime v w) :
    (d ∣ b*w ∧ d ∣ a*u ∧ d ∣ c*v) ↔
      (d ∣ c ∧ d ∣ w ∧ d ∣ a*u) := by
  constructor
  · rintro ⟨hbw, hau, hcv⟩
    have hac : d ∣ a*c := common_factor_cancel huv
      (by convert hau.mul_left c using 1 ; ring)
      (by convert hcv.mul_left a using 1 ; ring)
    have huw : d ∣ u*w := common_factor_cancel hab
      (by convert hau.mul_left w using 1 ; ring)
      (by convert hbw.mul_left u using 1 ; ring)
    have hdb : IsCoprime d b := (hab.symm.mul_right hbc).symm.of_isCoprime_of_dvd_left hac
    have hdv : IsCoprime d v := (huv.symm.mul_right hvw).symm.of_isCoprime_of_dvd_left huw
    exact ⟨hdv.dvd_of_dvd_mul_right hcv, hdb.dvd_of_dvd_mul_left hbw, hau⟩
  · rintro ⟨hc, hw, hau⟩
    exact ⟨hw.mul_left b, hau, hc.mul_right v⟩

private theorem signed_mul_iff {d e g x : ℤ} (he : e*e=1) (hg : g*g=1) :
    d ∣ (e*g)*x ↔ d ∣ x := by
  constructor
  · intro h
    have h' : (e*g)*((e*g)*x) = x := by
      calc
        _ = (e*e)*(g*g)*x := by ring
        _ = x := by rw [he, hg]; ring
    rw [← h']
    exact h.mul_left _
  · intro h
    exact h.mul_left _

/-- If the endpoint terms are related to the other endpoints by a step
recurrence with coefficient of absolute value L, a divisor of both opposite
endpoints divides their product iff it divides L squared. -/
theorem square_divisors {a b c u v w L e f g h d : ℤ}
    (hbc : IsCoprime b c) (hvw : IsCoprime v w)
    (he : e*e=1) (hg : g*g=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w)
    (hc : d ∣ c) (hw : d ∣ w) :
    d ∣ a*u ↔ d ∣ L^2 := by
  have hdiff : d ∣ a*u-(e*g)*(L^2*(b*v)) := by
    rw [ha, hu]
    convert dvd_add (hc.mul_left (f*(g*L*v+h*w))) (hw.mul_left (e*L*b*h)) using 1 ; ring
  have hshift : d ∣ a*u ↔ d ∣ (e*g)*(L^2*(b*v)) := by
    constructor
    · intro hd
      convert dvd_sub hd hdiff using 1 ; ring
    · intro hd
      convert dvd_add hdiff hd using 1 ; ring
  have hdb : IsCoprime d b := hbc.symm.of_isCoprime_of_dvd_left hc
  have hdv : IsCoprime d v := hvw.symm.of_isCoprime_of_dvd_left hw
  exact hshift.trans ((signed_mul_iff he hg).trans
    (hdb.mul_right hdv).dvd_mul_right_iff)

/-- Exact first triangle GCD under a signed second-order recurrence. -/
theorem first_triangle {a b c u v w L e f g h : ℤ}
    (hab : IsCoprime a b) (hbc : IsCoprime b c)
    (huv : IsCoprime u v) (hvw : IsCoprime v w)
    (he : e*e=1) (hg : g*g=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w) :
    gcd3 (b*w) (a*u) (c*v) = gcd3 c w (L^2) := by
  have hdvd (d : ℕ) : d ∣ gcd3 (b*w) (a*u) (c*v) ↔ d ∣ gcd3 c w (L^2) := by
    rw [dvd_gcd3_iff, dvd_gcd3_iff, triangle_divisors hab hbc huv hvw]
    constructor
    · rintro ⟨hc, hw, hau⟩
      exact ⟨hc, hw, (square_divisors hbc hvw he hg ha hu hc hw).mp hau⟩
    · rintro ⟨hc, hw, hL⟩
      exact ⟨hc, hw, (square_divisors hbc hvw he hg ha hu hc hw).mpr hL⟩
  exact Nat.dvd_antisymm ((hdvd _).mp (dvd_refl _)) ((hdvd _).mpr (dvd_refl _))

/-- Both triangle GCDs. All four recurrence coefficients may independently
be 1 or -1. In particular the result applies to both directions of the
Fibonacci recurrence. -/
theorem both_triangles {a b c u v w L e f g h : ℤ}
    (hab : IsCoprime a b) (hbc : IsCoprime b c)
    (huv : IsCoprime u v) (hvw : IsCoprime v w)
    (he : e*e=1) (hf : f*f=1) (hg : g*g=1) (hh : h*h=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w) :
    gcd3 (b*w) (a*u) (c*v) = gcd3 c w (L^2) ∧
    gcd3 (a*v) (c*w) (b*u) = gcd3 a u (L^2) := by
  constructor
  · exact first_triangle hab hbc huv hvw he hg ha hu
  · have hc : c=(-f*e)*L*b+f*a := by
      rw [ha]; linear_combination -c*hf
    have hw : w=(-h*g)*L*v+h*u := by
      rw [hu]; linear_combination -w*hh
    have he' : (-f*e)*(-f*e)=1 := by
      calc
        _ = (f*f)*(e*e) := by ring
        _ = 1 := by rw [hf, he, mul_one]
    have hg' : (-h*g)*(-h*g)=1 := by
      calc
        _ = (h*h)*(g*g) := by ring
        _ = 1 := by rw [hh, hg, mul_one]
    rw [gcd3_swap_outer]
    exact first_triangle hbc.symm hab.symm hvw.symm huv.symm he' hg' hc hw

/-! The common value when the two GCDs agree. -/

theorem common_endpoints {a b c u v w L e f g h : ℤ}
    (hab : IsCoprime a b)
    (he : e*e=1) (hf : f*f=1) (hh : h*h=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w) :
    Nat.gcd (gcd3 c w (L^2)) (gcd3 a u (L^2)) = gcd3 a u L := by
  have hdvd (d : ℕ) :
      d ∣ Nat.gcd (gcd3 c w (L^2)) (gcd3 a u (L^2)) ↔ d ∣ gcd3 a u L := by
    rw [Nat.dvd_gcd_iff, dvd_gcd3_iff, dvd_gcd3_iff, dvd_gcd3_iff]
    constructor
    · rintro ⟨⟨hc, _, _⟩, ha', hu', _⟩
      have hdb : IsCoprime (d : ℤ) b := hab.of_isCoprime_of_dvd_left ha'
      have hELb : (d : ℤ) ∣ e*(L*b) := by
        convert dvd_sub ha' (hc.mul_left f) using 1
        rw [ha]
        ring
      have hLb : (d : ℤ) ∣ L*b := (signed_mul_iff he (show (1:ℤ)*1=1 by norm_num)).mp
        (by simpa using hELb)
      exact ⟨ha', hu', hdb.dvd_of_dvd_mul_right hLb⟩
    · rintro ⟨ha', hu', hL⟩
      have hc : c=(-f*e)*L*b+f*a := by
        rw [ha]; linear_combination -c*hf
      have hw : w=(-h*g)*L*v+h*u := by
        rw [hu]; linear_combination -w*hh
      have hc' : (d : ℤ) ∣ c := by
        rw [hc]
        exact dvd_add ((hL.mul_left (-f*e)).mul_right b) (ha'.mul_left f)
      have hw' : (d : ℤ) ∣ w := by
        rw [hw]
        exact dvd_add ((hL.mul_left (-h*g)).mul_right v) (hu'.mul_left h)
      have hL2 : (d : ℤ) ∣ L^2 := by rw [pow_two]; exact hL.mul_right L
      exact ⟨⟨hc', hw', hL2⟩, ha', hu', hL2⟩
  exact Nat.dvd_antisymm ((hdvd _).mp (dvd_refl _)) ((hdvd _).mpr (dvd_refl _))

theorem common_if_equal {a b c u v w L e f g h : ℤ}
    (hab : IsCoprime a b)
    (he : e*e=1) (hf : f*f=1) (hh : h*h=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w)
    (hEq : gcd3 c w (L^2) = gcd3 a u (L^2)) :
    gcd3 c w (L^2) = gcd3 a u L := by
  have heq := common_endpoints hab he hf hh ha hu
  rwa [← hEq, Nat.gcd_self] at heq

/-! Remove the gcd of adjacent stride terms and then restore its scale. -/

/-- Adjacent terms in any signed stride triple have the same GCD. -/
theorem adjacent_gcd_equal {a b c L e f : ℤ}
    (hf : f*f=1) (ha : a=e*L*b+f*c) :
    Int.gcd a b = Int.gcd b c := by
  have hc : c=(-f*e)*L*b+f*a := by
    rw [ha]; linear_combination -c*hf
  apply Nat.dvd_antisymm
  · have hda := Int.gcd_dvd_left a b
    have hdb := Int.gcd_dvd_right a b
    have hdc : (Int.gcd a b : ℤ) ∣ c := by
      rw [hc]
      exact dvd_add (hdb.mul_left ((-f*e)*L)) (hda.mul_left f)
    exact Int.dvd_gcd hdb hdc
  · have hdb := Int.gcd_dvd_left b c
    have hdc := Int.gcd_dvd_right b c
    have hda : (Int.gcd b c : ℤ) ∣ a := by
      rw [ha]
      exact dvd_add (hdb.mul_left (e*L)) (hdc.mul_left f)
    exact Int.dvd_gcd hda hdb


private theorem normalise_triple {a b c L e f : ℤ} {d : ℕ}
    (hd₁ : Int.gcd a b = d) (hd₂ : Int.gcd b c = d) (hd : 0 < d)
    (ha : a=e*L*b+f*c) :
    IsCoprime (a/(d : ℤ)) (b/(d : ℤ)) ∧
    IsCoprime (b/(d : ℤ)) (c/(d : ℤ)) ∧
    a/(d : ℤ) = e*L*(b/(d : ℤ))+f*(c/(d : ℤ)) := by
  have hab : 0 < Int.gcd a b := by rw [hd₁]; exact hd
  have hbc : 0 < Int.gcd b c := by rw [hd₂]; exact hd
  have hda : (d : ℤ) ∣ a := by rw [← hd₁]; exact Int.gcd_dvd_left _ _
  have hdb : (d : ℤ) ∣ b := by rw [← hd₁]; exact Int.gcd_dvd_right _ _
  have hdc : (d : ℤ) ∣ c := by rw [← hd₂]; exact Int.gcd_dvd_right _ _
  constructor
  · apply Int.isCoprime_iff_nat_coprime.mpr
    change Int.gcd (a/(d : ℤ)) (b/(d : ℤ)) = 1
    simpa only [hd₁] using Int.gcd_ediv_gcd_ediv_gcd hab
  constructor
  · apply Int.isCoprime_iff_nat_coprime.mpr
    change Int.gcd (b/(d : ℤ)) (c/(d : ℤ)) = 1
    simpa only [hd₂] using Int.gcd_ediv_gcd_ediv_gcd hbc
  · apply mul_right_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
    calc
      (a/(d : ℤ))*(d : ℤ) = a := Int.ediv_mul_cancel hda
      _ = e*L*b+f*c := ha
      _ = e*L*((b/(d : ℤ))*(d : ℤ))+f*((c/(d : ℤ))*(d : ℤ)) := by
        rw [Int.ediv_mul_cancel hdb, Int.ediv_mul_cancel hdc]
      _ = _ := by ring

private theorem factor_product {x y : ℤ} {dx dy : ℕ}
    (hx : (dx : ℤ) ∣ x) (hy : (dy : ℤ) ∣ y) :
    x*y = ((dx*dy : ℕ):ℤ)*((x/(dx : ℤ))*(y/(dy : ℤ))) := by
  calc
    _ = ((x/(dx : ℤ))*(dx : ℤ))*((y/(dy : ℤ))*(dy : ℤ)) := by
      rw [Int.ediv_mul_cancel hx, Int.ediv_mul_cancel hy]
    _ = _ := by push_cast; ring

/-- Exact GCDs of the original, unnormalised triangles and their common
divisor, with the normalization explicitly represented by integer division. -/
theorem original_triangles {a b c u v w L e f g h : ℤ}
    (hx : 0 < Int.gcd a b) (hy : 0 < Int.gcd u v)
    (he : e*e=1) (hf : f*f=1) (hg : g*g=1) (hh : h*h=1)
    (ha : a=e*L*b+f*c) (hu : u=g*L*v+h*w) :
    let dx := Int.gcd a b
    let dy := Int.gcd u v
    gcd3 (b*w) (a*u) (c*v) = dx*dy*gcd3 (c/(dx : ℤ)) (w/(dy : ℤ)) (L^2) ∧
    gcd3 (a*v) (c*w) (b*u) = dx*dy*gcd3 (a/(dx : ℤ)) (u/(dy : ℤ)) (L^2) ∧
    Nat.gcd (gcd3 (b*w) (a*u) (c*v)) (gcd3 (a*v) (c*w) (b*u)) =
      dx*dy*gcd3 (a/(dx : ℤ)) (u/(dy : ℤ)) L := by
  let dx := Int.gcd a b
  let dy := Int.gcd u v
  have hax := adjacent_gcd_equal hf ha
  have huy := adjacent_gcd_equal hh hu
  have hda : (dx : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have hdb : (dx : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have hdc : (dx : ℤ) ∣ c := by
    change (Int.gcd a b : ℤ) ∣ c
    rw [hax]; exact Int.gcd_dvd_right _ _
  have hdu : (dy : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have hdv : (dy : ℤ) ∣ v := Int.gcd_dvd_right _ _
  have hdw : (dy : ℤ) ∣ w := by
    change (Int.gcd u v : ℤ) ∣ w
    rw [huy]; exact Int.gcd_dvd_right _ _
  rcases normalise_triple (d:=dx) rfl hax.symm hx ha with ⟨hab,hbc,ha'⟩
  rcases normalise_triple (d:=dy) rfl huy.symm hy hu with ⟨huv,hvw,hu'⟩
  obtain ⟨hA,hB⟩ := both_triangles hab hbc huv hvw he hf hg hh ha' hu'
  have Agr : gcd3 (b*w) (a*u) (c*v) = dx*dy*gcd3 (c/(dx : ℤ)) (w/(dy : ℤ)) (L^2) := by
    rw [factor_product hdb hdw, factor_product hda hdu, factor_product hdc hdv,
      gcd3_scale, hA]
  have Bgr : gcd3 (a*v) (c*w) (b*u) = dx*dy*gcd3 (a/(dx : ℤ)) (u/(dy : ℤ)) (L^2) := by
    rw [factor_product hda hdv, factor_product hdc hdw, factor_product hdb hdu,
      gcd3_scale, hB]
  refine ⟨Agr,Bgr,?_⟩
  rw [Agr, Bgr, Nat.gcd_mul_left, common_endpoints hab he hf hh ha' hu']

#print axioms original_triangles
#print axioms both_triangles
#print axioms common_if_equal

end Hosoya
