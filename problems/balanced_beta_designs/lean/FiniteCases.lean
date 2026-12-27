module

public import Mathlib.Tactic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Data.Nat.Squarefree
public section
namespace BalancedBeta

open scoped BigOperators

@[expose] def Phi (k R : ℕ) : ℕ := ∑ j ∈ Finset.range R, (k-1).choose j * (k+1).choose (j+1)

def phiFast (k R : ℕ) : ℕ := ∑ j ∈ Finset.range R, Nat.fast_choose (k-1) j * Nat.fast_choose (k+1) (j+1)

theorem phiFast_eq (k R : ℕ) : phiFast k R = Phi k R := by
  simp only [phiFast,Phi,← Nat.choose_eq_fast_choose]

def aBound (R k : ℕ) : ℕ := (Nat.sqrt (16*(R-1)*k+1)-1)/2

theorem le_aBound {R k a : ℕ} (h : a*(a+1) ≤ 4*(R-1)*k) : a ≤ aBound R k := by
  have hsq : (2*a+1)^2 ≤ 16*(R-1)*k+1 := by nlinarith
  have hs : 2*a+1 ≤ Nat.sqrt (16*(R-1)*k+1) := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)
  unfold aBound
  omega

def mBound (R k : ℕ) : ℕ := k+aBound R k+1

/-- The factor contributed by an integral prime power, and one otherwise. -/
def baseAt (n : ℕ) : ℕ :=
  let p := n.minFac
  if p ^ Nat.log p n = n then p else 1

theorem baseAt_pow {p s : ℕ} (hp : p.Prime) (hs : s ≠ 0) : baseAt (p^s) = p := by
  simp [baseAt,hp.pow_minFac hs,Nat.log_pow hp.one_lt]

def localProduct (k M : ℕ) : ℕ := ∏ t ∈ Finset.Ioc k M, baseAt t

theorem baseAt_pos (n : ℕ) : 0 < baseAt n := by
  dsimp only [baseAt]
  split <;> simp [Nat.minFac_pos]

theorem localProduct_pos (k M : ℕ) : 0 < localProduct k M :=
  Finset.prod_pos fun _ _ => baseAt_pos _

/-- A squarefree integer whose every prime factor has a corresponding power
in the interval must divide the product of interval prime-power bases. -/
theorem dvd_localProduct {F k M : ℕ} (hk : 1 ≤ k) (hF : Squarefree F)
    (hloc : ∀ p : ℕ, p.Prime → p ∣ F → ∃ s : ℕ, k < p^s ∧ p^s ≤ M) :
    F ∣ localProduct k M := by
  rw [← Nat.prod_primeFactors_of_squarefree hF, Nat.prod_primeFactors_dvd_iff
      (Nat.ne_of_gt (localProduct_pos k M))]
  intro p hp
  obtain ⟨hp',hdiv,hF'⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨s,h1,h2⟩ := hloc p hp' hdiv
  have hs : s ≠ 0 := by intro he; simp [he] at h1; omega
  have hmem : p^s ∈ Finset.Ioc k M := Finset.mem_Ioc.mpr ⟨h1,h2⟩
  have hd : p ∣ localProduct k M := by
    rw [← baseAt_pow hp' hs]
    exact Finset.dvd_prod_of_mem baseAt hmem
  exact Nat.mem_primeFactors.mpr ⟨hp',hd,Nat.ne_of_gt (localProduct_pos k M)⟩

/-- If consecutive powers of a prime skip the whole interval, no power is localized. -/
theorem skipped_power {p e k M : ℕ} (hp : p.Prime) (h1 : p^e ≤ k)
    (h2 : M < p^(e+1)) : ¬ ∃ s : ℕ, k < p^s ∧ p^s ≤ M := by
  rintro ⟨s,hs1,hs2⟩
  have hse : e+1 ≤ s := by
    by_contra! hse
    have H := Nat.pow_le_pow_right hp.pos (show s ≤ e by omega)
    omega
  have H := Nat.pow_le_pow_right hp.pos hse
  omega

private def candK (R m : ℕ) : ℕ := R*((R+1)*m+2)

private def blockProduct (b : ℕ) : ℕ := ∏ i ∈ Finset.range 100, (100*b+i+1)

/-- Coprimality with every block product rules out all prime divisors ≤M. -/
private theorem no_small_divisor {q M p : ℕ}
    (hc : ∀ b : Fin ((M+99)/100), Nat.Coprime q (blockProduct b))
    (hp : 0 < p) (hpm : p ≤ M) (hpd : p ∣ q) : p = 1 := by
  let b : Fin ((M+99)/100) := ⟨(p-1)/100,by omega⟩
  let i := (p-1)%100
  have him : i ∈ Finset.range 100 := Finset.mem_range.mpr (by dsimp [i]; omega)
  have he : 100*(b:ℕ)+i+1=p := by dsimp [b,i]; omega
  have hd : p ∣ blockProduct b := by
    rw [← he]
    exact Finset.dvd_prod_of_mem (fun j => 100*(b:ℕ)+j+1) him
  have hg := Nat.dvd_gcd hpd hd
  have hcg : Nat.gcd q (blockProduct b)=1 := hc b
  rw [hcg] at hg
  exact Nat.dvd_one.mp hg

private def witnessPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 53, 59, 61, 67, 73, 83, 163, 181, 233, 241, 353, 433, 571, 701, 719, 1019, 1279, 1493, 4049, 11177]

private theorem witnessPrime_isPrime {p : ℕ} (h : p ∈ witnessPrimes) : p.Prime := by
  simp only [witnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Each row gives an upper bound A on the largest triangular index,
a prime/exponent witness, or (p=0) a coprime divisor witness q=e. -/
private def Check (R m : ℕ) (w : ℕ × ℕ × ℕ) : Prop :=
  let k := candK R m
  let M := k+w.1+1
  let F := phiFast k R
  4*(R-1)*k < (w.1+1)*(w.1+2) ∧
  if w.2.1=0 then 1 < w.2.2 ∧ w.2.2 ∣ F ∧ (∀ b : Fin ((M+99)/100), Nat.Coprime w.2.2 (blockProduct b)) else
  w.2.1 ∈ witnessPrimes ∧ w.2.1 ∣ F ∧ (w.2.1^2 ∣ F ∨ (w.2.1^w.2.2 ≤ k ∧ M < w.2.1^(w.2.2+1)))

private instance (R m : ℕ) (w : ℕ × ℕ × ℕ) : Decidable (Check R m w) := by
  unfold Check
  infer_instance

private theorem checked_impossible {R m a : ℕ} {w : ℕ × ℕ × ℕ}
    (hk : 1 ≤ candK R m) (ha : a*(a+1) ≤ 4*(R-1)*(candK R m)) (hc : Check R m w)
    (hF : Squarefree (Phi (candK R m) R))
    (hloc : ∀ p : ℕ, p.Prime → p ∣ Phi (candK R m) R →
       ∃ s : ℕ, candK R m < p^s ∧ p^s ≤ candK R m+a+1) : False := by
  unfold Check at hc
  simp only [phiFast_eq] at hc
  obtain ⟨hb,hc⟩ := hc
  have haw : a ≤ w.1 := by
    by_contra! h
    have H := Nat.mul_le_mul (show w.1+1 ≤ a by omega) (show w.1+2 ≤ a+1 by omega)
    omega
  have hloc' : ∀ p : ℕ, p.Prime → p ∣ Phi (candK R m) R →
       ∃ s : ℕ, candK R m < p^s ∧ p^s ≤ candK R m+w.1+1 := by
    intro p hp hd
    obtain ⟨s,h1,h2⟩ := hloc p hp hd
    exact ⟨s,h1,by omega⟩
  split at hc
  · obtain ⟨hq,hqd,hcop⟩ := hc
    let p := w.2.2.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpq : p ∣ w.2.2 := Nat.minFac_dvd _
    obtain ⟨s,hs1,hs2⟩ := hloc' p hp (hpq.trans hqd)
    have hs : 1 ≤ s := by
      by_contra! h
      have he : s=0 := by omega
      rw [he,pow_zero] at hs1
      omega
    have hpp := Nat.pow_le_pow_right hp.pos hs
    rw [pow_one] at hpp
    exact hp.ne_one (no_small_divisor hcop hp.pos (hpp.trans hs2) hpq)
  · obtain ⟨hpm,hd,hbad⟩ := hc
    have hp := witnessPrime_isPrime hpm
    rcases hbad with hsq|⟨he,hskip⟩
    · exact (Nat.squarefree_iff_prime_squarefree.mp hF) w.2.1 hp (by simpa [pow_two] using hsq)
    · exact skipped_power hp he hskip (hloc' _ hp hd)


/-- Independently checked small witness blocks. -/
private def w_5_0 : List (ℕ × ℕ × ℕ) := [(32,5,2), (39,73,1), (45,2,7), (50,7,2), (54,163,1), (58,5,3), (62,7,2), (66,19,1), (69,83,1), (73,2,8), (76,2,8), (79,13,2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_0 : ∀ j : Fin 12, Check 5 (0+j+2) ((w_5_0).getD j (0,0,0)) := by decide
private def w_5_12 : List (ℕ × ℕ × ℕ) := [(82,0,11748553)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_12 : ∀ j : Fin 1, Check 5 (12+j+2) ((w_5_12).getD j (0,0,0)) := by decide
private def w_5_13 : List (ℕ × ℕ × ℕ) := [(85,7,3), (88,241,1), (90,5,3), (93,7,3), (95,2,9), (98,2,9), (100,233,1), (103,5,4), (105,2,9), (107,2,9), (109,7,0), (111,7,3), (114,2,9), (116,2,9), (118,7,3), (120,29,2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_13 : ∀ j : Fin 16, Check 5 (13+j+2) ((w_5_13).getD j (0,0,0)) := by decide
private def w_5_29 : List (ℕ × ℕ × ℕ) := [(122,1493,0), (124,5,4), (125,7,3), (127,11,2), (129,2,10), (131,2,10), (133,5,0), (135,19,2), (136,2,10), (138,2,10), (140,17,2), (142,5,4), (143,2,10), (145,2,10), (147,11,3), (148,7,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_29 : ∀ j : Fin 16, Check 5 (29+j+2) ((w_5_29).getD j (0,0,0)) := by decide
private def w_5_45 : List (ℕ × ℕ × ℕ) := [(150,2,10), (151,2,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_45 : ∀ j : Fin 2, Check 5 (45+j+2) ((w_5_45).getD j (0,0,0)) := by decide
private def w_5_47 : List (ℕ × ℕ × ℕ) := [(153,0,1111372279)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_47 : ∀ j : Fin 1, Check 5 (47+j+2) ((w_5_47).getD j (0,0,0)) := by decide
private def w_5_48 : List (ℕ × ℕ × ℕ) := [(154,7,3), (156,2,10), (157,2,10), (159,7,3), (160,7,3), (162,2,10), (163,2,10), (165,5,4), (166,17,2), (168,2,10), (169,2,10), (171,7,3), (172,5,0), (173,1279,1), (175,7,3), (176,13,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_48 : ∀ j : Fin 16, Check 5 (48+j+2) ((w_5_48).getD j (0,0,0)) := by decide
private def w_5_64 : List (ℕ × ℕ × ℕ) := [(177,11,3), (179,5,4), (180,2,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_64 : ∀ j : Fin 3, Check 5 (64+j+2) ((w_5_64).getD j (0,0,0)) := by decide
private def w_5_67 : List (ℕ × ℕ × ℕ) := [(181,0,14665902409)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_67 : ∀ j : Fin 1, Check 5 (67+j+2) ((w_5_67).getD j (0,0,0)) := by decide
private def w_5_68 : List (ℕ × ℕ × ℕ) := [(183,59,1), (184,2,11), (185,2,11), (187,31,2), (188,7,0), (189,2,11), (190,2,11), (192,5,4), (193,11,3), (194,2,11), (195,2,11), (197,7,4), (198,5,4), (199,2,11), (200,2,11), (201,7,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_68 : ∀ j : Fin 16, Check 5 (68+j+2) ((w_5_68).getD j (0,0,0)) := by decide
private def w_5_84 : List (ℕ × ℕ × ℕ) := [(203,67,1), (204,2,11), (205,2,11), (206,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_84 : ∀ j : Fin 4, Check 5 (84+j+2) ((w_5_84).getD j (0,0,0)) := by decide
private def w_5_88 : List (ℕ × ℕ × ℕ) := [(207,0,1004147757638357338841563)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_88 : ∀ j : Fin 1, Check 5 (88+j+2) ((w_5_88).getD j (0,0,0)) := by decide
private def w_5_89 : List (ℕ × ℕ × ℕ) := [(208,2,11), (210,2,11), (211,83,1), (212,19,2), (213,2,11), (214,2,11), (215,23,2), (216,13,3), (217,2,11), (218,2,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_89 : ∀ j : Fin 10, Check 5 (89+j+2) ((w_5_89).getD j (0,0,0)) := by decide
private def w_5_99 : List (ℕ × ℕ × ℕ) := [(220,0,637893959501)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_99 : ∀ j : Fin 1, Check 5 (99+j+2) ((w_5_99).getD j (0,0,0)) := by decide
private def w_5_100 : List (ℕ × ℕ × ℕ) := [(221,7,4), (222,2,11), (223,2,11), (224,29,2), (225,7,4), (226,2,11), (227,2,11), (228,7,4), (229,7,4), (230,2,11), (231,2,11), (232,7,4), (233,19,2), (234,2,11), (235,2,11), (236,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_100 : ∀ j : Fin 16, Check 5 (100+j+2) ((w_5_100).getD j (0,0,0)) := by decide
private def w_5_116 : List (ℕ × ℕ × ℕ) := [(237,53,2), (238,2,11), (239,2,11), (240,11,3), (241,5,5), (242,2,11), (243,2,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_116 : ∀ j : Fin 7, Check 5 (116+j+2) ((w_5_116).getD j (0,0,0)) := by decide
private def w_5_123 : List (ℕ × ℕ × ℕ) := [(244,0,20852369)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_123 : ∀ j : Fin 1, Check 5 (123+j+2) ((w_5_123).getD j (0,0,0)) := by decide
private def w_5_124 : List (ℕ × ℕ × ℕ) := [(245,17,2), (246,2,11), (247,571,1), (248,59,2), (249,7,4), (250,7,4), (251,5,5), (252,11,3), (253,7,0), (254,31,2), (255,17,2), (256,5,0), (257,7,4), (258,2,12), (259,2,12), (259,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_124 : ∀ j : Fin 16, Check 5 (124+j+2) ((w_5_124).getD j (0,0,0)) := by decide
private def w_5_140 : List (ℕ × ℕ × ℕ) := [(260,5,5), (261,2,12), (262,2,12), (263,7,0), (264,29,2), (265,2,12), (266,2,12), (267,73,1), (268,13,3), (269,2,12), (269,2,12), (270,17,2), (271,11,3), (272,2,12), (273,2,12), (274,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_140 : ∀ j : Fin 16, Check 5 (140+j+2) ((w_5_140).getD j (0,0,0)) := by decide
private def w_5_156 : List (ℕ × ℕ × ℕ) := [(275,7,4), (276,2,12), (276,2,12), (277,19,2), (278,5,0), (279,2,12), (280,2,12), (281,7,4), (282,7,4), (282,2,12), (283,2,12), (284,7,4), (285,17,3), (286,2,12), (287,2,12), (287,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_156 : ∀ j : Fin 16, Check 5 (156+j+2) ((w_5_156).getD j (0,0,0)) := by decide
private def w_5_172 : List (ℕ × ℕ × ℕ) := [(288,0,125639)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_172 : ∀ j : Fin 1, Check 5 (172+j+2) ((w_5_172).getD j (0,0,0)) := by decide
private def w_5_173 : List (ℕ × ℕ × ℕ) := [(289,2,12), (290,2,12), (291,5,5), (292,11177,0), (292,2,12), (293,2,12), (294,1019,1), (295,5,5), (296,2,12), (296,2,12), (297,67,2), (298,7,4), (299,2,12), (300,2,12), (300,13,3), (301,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_173 : ∀ j : Fin 16, Check 5 (173+j+2) ((w_5_173).getD j (0,0,0)) := by decide
private def w_5_189 : List (ℕ × ℕ × ℕ) := [(302,2,12), (303,2,12), (304,7,4), (304,7,0), (305,2,12), (306,2,12), (307,5,5), (308,11,3), (308,2,12), (309,2,12), (310,7,4), (311,5,5), (311,2,12), (312,2,12), (313,61,2), (314,41,2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_189 : ∀ j : Fin 16, Check 5 (189+j+2) ((w_5_189).getD j (0,0,0)) := by decide
private def w_5_205 : List (ℕ × ℕ × ℕ) := [(314,2,12), (315,2,12), (316,11,3), (317,11,3), (317,2,12), (318,2,12), (319,37,2), (320,7,4), (320,2,12), (321,2,12), (322,5,5), (323,7,4), (323,2,12), (324,2,12), (325,7,0), (326,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_205 : ∀ j : Fin 16, Check 5 (205+j+2) ((w_5_205).getD j (0,0,0)) := by decide
private def w_5_221 : List (ℕ × ℕ × ℕ) := [(326,2,12), (327,2,12), (328,7,4), (329,181,1), (329,2,12), (330,2,12), (331,7,4), (332,701,1), (332,2,12), (333,2,12), (334,29,2), (334,13,0), (335,2,12), (336,2,12), (337,5,0), (337,17,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_221 : ∀ j : Fin 16, Check 5 (221+j+2) ((w_5_221).getD j (0,0,0)) := by decide
private def w_5_237 : List (ℕ × ℕ × ℕ) := [(338,2,12), (339,2,12), (339,13,3), (340,5,5), (341,2,12), (341,2,12), (342,17,3), (343,7,4), (344,2,12), (344,2,12), (345,7,4), (346,7,4), (346,2,12), (347,2,12), (348,7,4), (348,11,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_237 : ∀ j : Fin 16, Check 5 (237+j+2) ((w_5_237).getD j (0,0,0)) := by decide
private def w_5_253 : List (ℕ × ℕ × ℕ) := [(349,2,12), (350,2,12), (350,5,5), (351,23,2), (352,2,12), (352,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_253 : ∀ j : Fin 6, Check 5 (253+j+2) ((w_5_253).getD j (0,0,0)) := by decide
private def w_5_259 : List (ℕ × ℕ × ℕ) := [(353,0,4945949575879763155886371009)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_259 : ∀ j : Fin 1, Check 5 (259+j+2) ((w_5_259).getD j (0,0,0)) := by decide
private def w_5_260 : List (ℕ × ℕ × ℕ) := [(354,5,0), (355,7,4), (355,7,4), (356,11,3), (357,19,3), (357,5,5), (358,83,2), (359,353,1), (359,7,0), (360,7,4), (361,5,5), (361,13,3), (362,7,4), (363,2,13), (363,2,13), (364,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_260 : ∀ j : Fin 16, Check 5 (260+j+2) ((w_5_260).getD j (0,0,0)) := by decide
private def w_5_276 : List (ℕ × ℕ × ℕ) := [(365,7,4), (365,2,13), (366,2,13), (366,7,0), (367,5,5), (368,2,13), (368,2,13), (369,7,4), (370,11,0), (370,2,13), (371,2,13), (372,17,3), (372,31,2), (373,2,13), (374,2,13), (374,13,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_276 : ∀ j : Fin 16, Check 5 (276+j+2) ((w_5_276).getD j (0,0,0)) := by decide
private def w_5_292 : List (ℕ × ℕ × ℕ) := [(375,19,3), (376,2,13), (376,2,13), (377,5,5), (377,7,4), (378,2,13), (379,2,13), (379,4049,1), (380,5,5), (381,2,13), (381,2,13), (382,7,4), (382,7,4), (383,2,13), (384,2,13), (384,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_292 : ∀ j : Fin 16, Check 5 (292+j+2) ((w_5_292).getD j (0,0,0)) := by decide
private def w_5_308 : List (ℕ × ℕ × ℕ) := [(385,719,1), (386,2,13), (386,2,13), (387,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_308 : ∀ j : Fin 4, Check 5 (308+j+2) ((w_5_308).getD j (0,0,0)) := by decide
private def w_5_312 : List (ℕ × ℕ × ℕ) := [(387,0,22641192536609)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_312 : ∀ j : Fin 1, Check 5 (312+j+2) ((w_5_312).getD j (0,0,0)) := by decide
private def w_5_313 : List (ℕ × ℕ × ℕ) := [(388,2,13), (389,2,13), (389,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_313 : ∀ j : Fin 3, Check 5 (313+j+2) ((w_5_313).getD j (0,0,0)) := by decide
private def w_5_316 : List (ℕ × ℕ × ℕ) := [(390,0,3921079)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_316 : ∀ j : Fin 1, Check 5 (316+j+2) ((w_5_316).getD j (0,0,0)) := by decide
private def w_5_317 : List (ℕ × ℕ × ℕ) := [(391,2,13), (391,2,13), (392,31,2), (392,5,5), (393,2,13), (394,2,13), (394,13,3), (395,7,4), (395,2,13), (396,2,13), (397,41,2), (397,7,0), (398,2,13), (398,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_5_317 : ∀ j : Fin 14, Check 5 (317+j+2) ((w_5_317).getD j (0,0,0)) := by decide
private def w_6_0 : List (ℕ × ℕ × ℕ) := [(43,3,4), (52,2,7), (59,2,7), (66,2,0), (72,5,3), (77,2,8), (82,2,8), (87,2,0), (92,7,3), (96,3,5), (101,2,9), (105,2,0), (109,3,5), (112,2,9), (116,2,9), (120,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_0 : ∀ j : Fin 16, Check 6 (0+j+2) ((w_6_0).getD j (0,0,0)) := by decide
private def w_6_16 : List (ℕ × ℕ × ℕ) := [(123,7,3), (126,2,9), (130,2,9), (133,2,0), (136,5,4), (139,3,6), (142,7,3), (145,2,0), (148,3,0), (150,2,10), (153,2,10), (156,2,0), (159,7,3), (161,2,10), (164,2,10), (166,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_16 : ∀ j : Fin 16, Check 6 (16+j+2) ((w_6_16).getD j (0,0,0)) := by decide
private def w_6_32 : List (ℕ × ℕ × ℕ) := [(169,5,4), (171,2,10), (174,2,10), (176,2,0), (178,3,6), (181,2,10), (183,2,10), (185,2,0), (187,7,3), (190,2,10), (192,3,0), (194,2,0), (196,5,0), (198,3,6), (200,5,4), (202,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_32 : ∀ j : Fin 16, Check 6 (32+j+2) ((w_6_32).getD j (0,0,0)) := by decide
private def w_6_48 : List (ℕ × ℕ × ℕ) := [(205,7,3), (207,2,11), (209,2,11), (211,2,0), (213,7,0), (215,2,11), (216,2,11), (218,2,0), (220,7,4), (222,2,11), (224,2,11), (226,2,0), (228,3,0), (230,2,11), (231,2,11), (233,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_48 : ∀ j : Fin 16, Check 6 (48+j+2) ((w_6_48).getD j (0,0,0)) := by decide
private def w_6_64 : List (ℕ × ℕ × ℕ) := [(235,5,4), (237,2,11), (239,2,11), (240,2,0), (242,7,4), (244,2,11), (245,2,11), (247,2,0), (249,3,7), (250,2,11), (252,2,11), (254,2,0), (255,7,4), (257,2,11), (259,2,11), (260,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_64 : ∀ j : Fin 16, Check 6 (64+j+2) ((w_6_64).getD j (0,0,0)) := by decide
private def w_6_80 : List (ℕ × ℕ × ℕ) := [(262,7,0), (264,2,11), (265,2,11), (267,2,0), (268,3,7), (270,2,11), (271,2,11), (273,2,0), (274,7,4), (276,5,5), (277,3,7), (279,2,0), (280,5,0), (282,3,7), (283,5,0), (285,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_80 : ∀ j : Fin 16, Check 6 (80+j+2) ((w_6_80).getD j (0,0,0)) := by decide
private def w_6_96 : List (ℕ × ℕ × ℕ) := [(286,3,0), (288,2,12), (289,2,12), (291,2,0), (292,7,4), (294,2,12), (295,2,12), (296,2,0), (298,5,5), (299,2,12), (301,2,12), (302,2,0), (303,3,7), (305,2,12), (306,2,12), (307,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_96 : ∀ j : Fin 16, Check 6 (96+j+2) ((w_6_96).getD j (0,0,0)) := by decide
private def w_6_112 : List (ℕ × ℕ × ℕ) := [(309,7,4), (310,2,12), (312,2,12), (313,2,0), (314,7,4), (316,2,12), (317,2,12), (318,2,0), (320,3,7), (321,2,12), (322,2,12), (323,2,0), (325,5,5), (326,2,12), (327,2,12), (329,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_112 : ∀ j : Fin 16, Check 6 (112+j+2) ((w_6_112).getD j (0,0,0)) := by decide
private def w_6_128 : List (ℕ × ℕ × ℕ) := [(330,7,4), (331,2,12), (332,2,12), (334,2,0), (335,3,0), (336,2,12), (337,2,12), (339,2,0), (340,7,0), (341,2,12), (342,2,12), (344,2,0), (345,7,4), (346,2,12), (347,2,12), (348,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_128 : ∀ j : Fin 16, Check 6 (128+j+2) ((w_6_128).getD j (0,0,0)) := by decide
private def w_6_144 : List (ℕ × ℕ × ℕ) := [(350,3,7), (351,2,12), (352,2,12), (353,2,0), (354,7,4), (355,2,12), (357,2,12), (358,2,0), (359,7,4), (360,2,12), (361,2,12), (362,2,0), (364,3,8), (365,2,12), (366,2,12), (367,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_144 : ∀ j : Fin 16, Check 6 (144+j+2) ((w_6_144).getD j (0,0,0)) := by decide
private def w_6_160 : List (ℕ × ℕ × ℕ) := [(368,5,0), (369,2,12), (370,2,12), (372,2,0), (373,5,5), (374,2,12), (375,2,12), (376,2,0), (377,3,0), (378,2,12), (379,2,12), (381,2,0), (382,7,4), (383,2,12), (384,2,12), (385,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_160 : ∀ j : Fin 16, Check 6 (160+j+2) ((w_6_160).getD j (0,0,0)) := by decide
private def w_6_176 : List (ℕ × ℕ × ℕ) := [(386,7,4), (387,2,12), (388,2,12), (389,2,0), (390,3,8), (391,2,12), (392,2,12), (394,2,0), (395,5,0), (396,5,5), (397,3,0), (398,2,0), (399,7,4), (400,3,8), (401,7,4), (402,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_176 : ∀ j : Fin 16, Check 6 (176+j+2) ((w_6_176).getD j (0,0,0)) := by decide
private def w_6_192 : List (ℕ × ℕ × ℕ) := [(403,3,8), (404,2,13), (405,2,13), (406,2,0), (407,5,5), (408,2,13), (409,2,13), (410,2,0), (411,7,4), (412,2,13), (413,2,13), (414,2,0), (415,3,0), (416,2,13), (417,2,13), (418,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_192 : ∀ j : Fin 16, Check 6 (192+j+2) ((w_6_192).getD j (0,0,0)) := by decide
private def w_6_208 : List (ℕ × ℕ × ℕ) := [(419,7,4), (420,2,13), (421,2,13), (422,2,0), (423,7,4), (424,2,13), (425,2,13), (426,2,0), (427,3,8), (428,2,13), (429,2,13), (430,2,0), (431,5,5), (432,2,13), (433,2,13), (434,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_208 : ∀ j : Fin 16, Check 6 (208+j+2) ((w_6_208).getD j (0,0,0)) := by decide
private def w_6_224 : List (ℕ × ℕ × ℕ) := [(435,5,5), (436,2,13), (437,2,13), (438,2,0), (439,3,8), (440,2,13), (441,2,13), (442,2,0), (443,5,5), (444,2,13), (445,2,13), (445,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_6_224 : ∀ j : Fin 12, Check 6 (224+j+2) ((w_6_224).getD j (0,0,0)) := by decide
private def w_7_0 : List (ℕ × ℕ × ℕ) := [(54,2,0), (65,2,0), (75,2,0), (83,2,0), (91,2,0), (98,2,0), (104,2,0), (111,2,0), (116,2,0), (122,2,0), (127,2,0), (132,2,0), (137,2,0), (142,2,0), (147,2,0), (151,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_0 : ∀ j : Fin 16, Check 7 (0+j+2) ((w_7_0).getD j (0,0,0)) := by decide
private def w_7_16 : List (ℕ × ℕ × ℕ) := [(156,2,0), (160,2,0), (164,2,0), (168,2,0), (172,2,0), (176,2,0), (180,2,0), (183,2,0), (187,2,0), (190,2,0), (194,2,0), (197,2,0), (201,2,0), (204,2,0), (207,2,0), (210,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_16 : ∀ j : Fin 16, Check 7 (16+j+2) ((w_7_16).getD j (0,0,0)) := by decide
private def w_7_32 : List (ℕ × ℕ × ℕ) := [(214,2,0), (217,2,0), (220,2,0), (223,2,0), (226,2,0), (229,2,0), (232,2,0), (234,2,0), (237,2,0), (240,2,0), (243,2,0), (246,2,0), (248,2,0), (251,2,0), (254,2,0), (256,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_32 : ∀ j : Fin 16, Check 7 (32+j+2) ((w_7_32).getD j (0,0,0)) := by decide
private def w_7_48 : List (ℕ × ℕ × ℕ) := [(259,2,0), (261,2,0), (264,2,0), (267,2,0), (269,2,0), (272,2,0), (274,2,0), (276,2,0), (279,2,0), (281,2,0), (284,2,0), (286,2,0), (288,2,0), (291,2,0), (293,2,0), (295,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_48 : ∀ j : Fin 16, Check 7 (48+j+2) ((w_7_48).getD j (0,0,0)) := by decide
private def w_7_64 : List (ℕ × ℕ × ℕ) := [(297,2,0), (300,2,0), (302,2,0), (304,2,0), (306,2,0), (308,2,0), (311,2,0), (313,2,0), (315,2,0), (317,2,0), (319,2,0), (321,2,0), (323,2,0), (325,2,0), (327,2,0), (329,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_64 : ∀ j : Fin 16, Check 7 (64+j+2) ((w_7_64).getD j (0,0,0)) := by decide
private def w_7_80 : List (ℕ × ℕ × ℕ) := [(331,2,0), (333,2,0), (336,2,0), (337,2,0), (339,2,0), (341,2,0), (343,2,0), (345,2,0), (347,2,0), (349,2,0), (351,2,0), (353,2,0), (355,2,0), (357,2,0), (359,2,0), (361,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_80 : ∀ j : Fin 16, Check 7 (80+j+2) ((w_7_80).getD j (0,0,0)) := by decide
private def w_7_96 : List (ℕ × ℕ × ℕ) := [(362,2,0), (364,2,0), (366,2,0), (368,2,0), (370,2,0), (372,2,0), (373,2,0), (375,2,0), (377,2,0), (379,2,0), (380,2,0), (382,2,0), (384,2,0), (386,2,0), (387,2,0), (389,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_96 : ∀ j : Fin 16, Check 7 (96+j+2) ((w_7_96).getD j (0,0,0)) := by decide
private def w_7_112 : List (ℕ × ℕ × ℕ) := [(391,2,0), (393,2,0), (394,2,0), (396,2,0), (398,2,0), (399,2,0), (401,2,0), (403,2,0), (404,2,0), (406,2,0), (408,2,0), (409,2,0), (411,2,0), (413,2,0), (414,2,0), (416,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_112 : ∀ j : Fin 16, Check 7 (112+j+2) ((w_7_112).getD j (0,0,0)) := by decide
private def w_7_128 : List (ℕ × ℕ × ℕ) := [(417,2,0), (419,2,0), (421,2,0), (422,2,0), (424,2,0), (425,2,0), (427,2,0), (428,2,0), (430,2,0), (432,2,0), (433,2,0), (435,2,0), (436,2,0), (438,2,0), (439,2,0), (441,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_128 : ∀ j : Fin 16, Check 7 (128+j+2) ((w_7_128).getD j (0,0,0)) := by decide
private def w_7_144 : List (ℕ × ℕ × ℕ) := [(442,2,0), (444,2,0), (445,2,0), (447,2,0), (448,2,0), (450,2,0), (451,2,0), (453,2,0), (454,2,0), (456,2,0), (457,2,0), (459,2,0), (460,2,0), (462,2,0), (463,2,0), (465,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_144 : ∀ j : Fin 16, Check 7 (144+j+2) ((w_7_144).getD j (0,0,0)) := by decide
private def w_7_160 : List (ℕ × ℕ × ℕ) := [(466,2,0), (467,2,0), (469,2,0), (470,2,0), (472,2,0), (473,2,0), (475,2,0), (476,2,0), (477,2,0), (479,2,0), (480,2,0), (482,2,0), (483,2,0), (484,2,0), (486,2,0), (487,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_160 : ∀ j : Fin 16, Check 7 (160+j+2) ((w_7_160).getD j (0,0,0)) := by decide
private def w_7_176 : List (ℕ × ℕ × ℕ) := [(488,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_7_176 : ∀ j : Fin 1, Check 7 (176+j+2) ((w_7_176).getD j (0,0,0)) := by decide
private def w_8_0 : List (ℕ × ℕ × ℕ) := [(66,3,4), (80,3,0), (91,3,5), (102,2,0), (111,3,0), (120,2,9), (128,3,5), (135,2,0), (143,3,6), (149,2,9), (156,3,0), (162,2,0), (168,3,6), (174,2,10), (180,3,6), (185,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_0 : ∀ j : Fin 16, Check 8 (0+j+2) ((w_8_0).getD j (0,0,0)) := by decide
private def w_8_16 : List (ℕ × ℕ × ℕ) := [(191,3,0), (196,2,10), (201,3,6), (206,2,0), (211,3,6), (215,2,10), (220,3,0), (224,2,0), (229,3,6), (233,3,0), (238,11,3), (242,2,0), (246,3,0), (250,2,11), (254,3,7), (258,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_16 : ∀ j : Fin 16, Check 8 (16+j+2) ((w_8_16).getD j (0,0,0)) := by decide
private def w_8_32 : List (ℕ × ℕ × ℕ) := [(262,3,7), (265,2,11), (269,3,0), (273,2,0), (277,3,7), (280,2,11), (284,3,7), (287,2,0), (291,3,0), (294,2,11), (298,3,7), (301,2,0), (304,3,7), (308,2,11), (311,3,0), (314,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_32 : ∀ j : Fin 16, Check 8 (32+j+2) ((w_8_32).getD j (0,0,0)) := by decide
private def w_8_48 : List (ℕ × ℕ × ℕ) := [(317,3,7), (320,2,11), (323,3,7), (327,2,0), (330,3,0), (333,3,7), (336,3,7), (339,2,0), (342,3,7), (345,2,12), (347,3,0), (350,2,0), (353,3,7), (356,2,12), (359,3,7), (362,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_48 : ∀ j : Fin 16, Check 8 (48+j+2) ((w_8_48).getD j (0,0,0)) := by decide
private def w_8_64 : List (ℕ × ℕ × ℕ) := [(364,3,0), (367,2,12), (370,3,7), (373,2,0), (375,3,7), (378,2,12), (381,3,0), (383,2,0), (386,3,7), (388,2,12), (391,3,7), (394,2,0), (396,3,0), (399,2,12), (401,3,7), (404,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_64 : ∀ j : Fin 16, Check 8 (64+j+2) ((w_8_64).getD j (0,0,0)) := by decide
private def w_8_80 : List (ℕ × ℕ × ℕ) := [(406,3,7), (409,2,12), (411,3,0), (413,2,0), (416,5,5), (418,2,12), (421,7,4), (423,2,0), (425,3,0), (428,2,12), (430,3,8), (433,2,0), (435,3,8), (437,2,12), (439,3,0), (442,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_80 : ∀ j : Fin 16, Check 8 (80+j+2) ((w_8_80).getD j (0,0,0)) := by decide
private def w_8_96 : List (ℕ × ℕ × ℕ) := [(444,3,8), (446,2,12), (448,3,8), (451,2,0), (453,3,0), (455,2,12), (457,3,8), (460,2,0), (462,3,8), (464,2,12), (466,3,0), (468,2,0), (470,3,8), (473,3,0), (475,3,8), (477,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_96 : ∀ j : Fin 16, Check 8 (96+j+2) ((w_8_96).getD j (0,0,0)) := by decide
private def w_8_112 : List (ℕ × ℕ × ℕ) := [(479,3,0), (481,2,13), (483,3,8), (485,2,0), (487,3,8), (489,2,13), (491,3,0), (493,2,0), (495,3,8), (497,2,13), (499,3,8), (501,2,0), (503,3,0), (505,2,13), (507,3,8), (509,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_112 : ∀ j : Fin 16, Check 8 (112+j+2) ((w_8_112).getD j (0,0,0)) := by decide
private def w_8_128 : List (ℕ × ℕ × ℕ) := [(511,3,8), (513,2,13), (515,3,0), (517,2,0), (519,3,8), (521,2,13), (523,3,8), (525,2,0), (527,3,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_8_128 : ∀ j : Fin 9, Check 8 (128+j+2) ((w_8_128).getD j (0,0,0)) := by decide
private def w_9_0 : List (ℕ × ℕ × ℕ) := [(79,2,0), (95,3,5), (109,5,3), (121,5,0), (133,3,0), (143,2,9), (153,2,9), (162,3,6), (170,2,0), (179,5,4), (186,3,6), (194,2,10), (201,5,4), (208,2,10), (215,2,10), (222,5,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_0 : ∀ j : Fin 16, Check 9 (0+j+2) ((w_9_0).getD j (0,0,0)) := by decide
private def w_9_16 : List (ℕ × ℕ × ℕ) := [(228,2,0), (234,5,4), (240,5,0), (246,3,6), (252,5,4), (257,2,11), (263,2,11), (268,5,0), (274,2,0), (279,3,7), (284,5,0), (289,2,11), (294,3,7), (299,2,11), (304,2,11), (308,3,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_16 : ∀ j : Fin 16, Check 9 (16+j+2) ((w_9_16).getD j (0,0,0)) := by decide
private def w_9_32 : List (ℕ × ℕ × ℕ) := [(313,2,0), (317,5,0), (322,3,7), (326,2,11), (331,5,0), (335,2,11), (339,2,11), (343,5,5), (348,2,0), (352,5,0), (356,5,5), (360,3,7), (364,5,5), (368,2,12), (372,2,12), (375,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_32 : ∀ j : Fin 16, Check 9 (32+j+2) ((w_9_32).getD j (0,0,0)) := by decide
private def w_9_48 : List (ℕ × ℕ × ℕ) := [(379,2,0), (383,3,0), (387,5,5), (390,2,12), (394,3,7), (398,2,12), (401,2,12), (405,3,7), (408,2,0), (412,5,5), (415,3,0), (419,2,12), (422,5,5), (426,2,12), (429,2,12), (432,5,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_48 : ∀ j : Fin 16, Check 9 (48+j+2) ((w_9_48).getD j (0,0,0)) := by decide
private def w_9_64 : List (ℕ × ℕ × ℕ) := [(436,2,0), (439,5,5), (442,5,0), (445,2,12), (449,5,0), (452,2,12), (455,2,12), (458,5,0), (461,2,0), (464,3,8), (467,5,5), (471,2,12), (474,3,0), (477,2,12), (480,2,12), (483,3,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_64 : ∀ j : Fin 16, Check 9 (64+j+2) ((w_9_64).getD j (0,0,0)) := by decide
private def w_9_80 : List (ℕ × ℕ × ℕ) := [(486,2,0), (489,5,0), (491,3,8), (494,2,12), (497,5,5), (500,3,0), (503,5,0), (506,5,5), (509,2,0), (512,5,5), (514,5,5), (517,2,13), (520,5,5), (523,2,13), (525,2,13), (528,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_80 : ∀ j : Fin 16, Check 9 (80+j+2) ((w_9_80).getD j (0,0,0)) := by decide
private def w_9_96 : List (ℕ × ℕ × ℕ) := [(531,2,0), (534,3,8), (536,5,0), (539,2,13), (542,3,8), (544,2,13), (547,2,13), (549,3,0), (552,2,0), (555,5,5), (557,3,8), (560,2,13), (562,5,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_9_96 : ∀ j : Fin 13, Check 9 (96+j+2) ((w_9_96).getD j (0,0,0)) := by decide
private def w_10_0 : List (ℕ × ℕ × ℕ) := [(92,11,2), (111,2,0), (128,11,2), (142,2,0), (155,2,9), (168,2,0), (179,11,2), (190,3,0), (200,3,6), (209,2,0), (219,3,0), (227,2,0), (236,2,10), (244,2,0), (252,2,10), (260,11,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_0 : ∀ j : Fin 16, Check 10 (0+j+2) ((w_10_0).getD j (0,0,0)) := by decide
private def w_10_16 : List (ℕ × ℕ × ℕ) := [(267,11,0), (275,2,0), (282,3,7), (289,2,0), (295,2,11), (302,2,0), (308,2,11), (315,2,11), (321,11,3), (327,2,0), (333,3,0), (339,2,0), (345,2,11), (350,2,0), (356,2,11), (361,2,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_16 : ∀ j : Fin 16, Check 10 (16+j+2) ((w_10_16).getD j (0,0,0)) := by decide
private def w_10_32 : List (ℕ × ℕ × ℕ) := [(367,3,7), (372,2,0), (378,3,0), (383,2,0), (388,2,12), (393,2,0), (398,2,12), (403,2,12), (408,3,7), (413,2,0), (417,11,3), (422,2,0), (427,2,12), (431,2,0), (436,2,12), (440,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_32 : ∀ j : Fin 16, Check 10 (32+j+2) ((w_10_32).getD j (0,0,0)) := by decide
private def w_10_48 : List (ℕ × ℕ × ℕ) := [(445,3,0), (449,2,0), (454,11,3), (458,2,0), (462,2,12), (466,2,0), (471,2,12), (475,2,12), (479,11,3), (483,2,0), (487,3,0), (491,2,0), (495,2,12), (499,2,0), (503,2,12), (507,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_48 : ∀ j : Fin 16, Check 10 (48+j+2) ((w_10_48).getD j (0,0,0)) := by decide
private def w_10_64 : List (ℕ × ℕ × ℕ) := [(511,3,0), (515,2,0), (519,3,8), (522,2,0), (526,5,5), (530,2,0), (534,3,8), (537,11,0), (541,3,8), (545,2,0), (548,11,3), (552,2,0), (555,2,13), (559,2,0), (562,2,13), (566,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_64 : ∀ j : Fin 16, Check 10 (64+j+2) ((w_10_64).getD j (0,0,0)) := by decide
private def w_10_80 : List (ℕ × ℕ × ℕ) := [(569,3,8), (573,2,0), (576,3,0), (580,2,0), (583,2,13), (587,2,0), (590,2,13), (593,2,13), (597,3,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_10_80 : ∀ j : Fin 9, Check 10 (80+j+2) ((w_10_80).getD j (0,0,0)) := by decide
private def w_11_0 : List (ℕ × ℕ × ℕ) := [(106,2,8), (128,3,5), (147,2,0), (164,2,0), (179,2,9), (194,13,2), (207,2,0), (219,2,0), (231,2,10), (242,2,10), (252,2,0), (263,2,0), (272,3,6), (282,433,1), (291,2,0), (300,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_11_0 : ∀ j : Fin 16, Check 11 (0+j+2) ((w_11_0).getD j (0,0,0)) := by decide
private def w_11_16 : List (ℕ × ℕ × ℕ) := [(309,2,11), (317,2,11), (325,2,0), (333,2,0), (341,2,11), (349,2,11), (356,2,0), (364,2,0), (371,2,11), (378,2,11), (385,2,0), (391,2,0), (398,3,7), (405,2,12), (411,2,0), (417,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_11_16 : ∀ j : Fin 16, Check 11 (16+j+2) ((w_11_16).getD j (0,0,0)) := by decide
private def w_11_32 : List (ℕ × ℕ × ℕ) := [(424,2,12), (430,2,12), (436,2,0), (442,2,0), (448,2,12), (454,2,12), (460,2,0), (465,2,0), (471,2,12), (476,2,12), (482,2,0), (487,2,0), (493,2,12), (498,2,12), (503,2,0), (509,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_11_32 : ∀ j : Fin 16, Check 11 (32+j+2) ((w_11_32).getD j (0,0,0)) := by decide
private def w_11_48 : List (ℕ × ℕ × ℕ) := [(514,2,12), (519,2,12), (524,2,0), (529,2,0), (534,2,12), (539,2,12), (544,2,0), (548,2,0), (553,5,5), (558,3,8), (563,2,0), (567,2,0), (572,2,13), (577,2,13), (581,2,0), (586,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_11_48 : ∀ j : Fin 16, Check 11 (48+j+2) ((w_11_48).getD j (0,0,0)) := by decide
private def w_11_64 : List (ℕ × ℕ × ℕ) := [(590,2,13), (595,2,13), (599,2,0), (603,2,0), (608,2,13), (612,2,13), (616,2,0), (621,2,0), (625,2,13), (629,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_11_64 : ∀ j : Fin 10, Check 11 (64+j+2) ((w_11_64).getD j (0,0,0)) := by decide
private def w_12_0 : List (ℕ × ℕ × ℕ) := [(121,13,2), (146,2,0), (168,2,9), (187,2,9), (205,3,6), (221,2,0), (236,2,10), (250,2,10), (263,5,4), (276,2,0), (288,3,6), (299,2,11), (311,5,4), (322,2,0), (332,2,11), (342,2,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_12_0 : ∀ j : Fin 16, Check 12 (0+j+2) ((w_12_0).getD j (0,0,0)) := by decide
private def w_12_16 : List (ℕ × ℕ × ℕ) := [(352,3,0), (362,2,0), (371,2,11), (380,2,11), (389,7,4), (398,2,0), (406,3,7), (415,5,0), (423,7,4), (431,2,0), (439,2,12), (446,2,12), (454,3,7), (461,2,0), (469,2,12), (476,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_12_16 : ∀ j : Fin 16, Check 12 (16+j+2) ((w_12_16).getD j (0,0,0)) := by decide
private def w_12_32 : List (ℕ × ℕ × ℕ) := [(483,5,5), (490,2,0), (497,2,12), (504,2,12), (511,13,3), (517,2,0), (524,2,12), (530,2,12), (537,3,8), (543,2,0), (550,2,12), (556,2,12), (562,7,4), (568,2,0), (574,2,12), (580,13,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_12_32 : ∀ j : Fin 16, Check 12 (32+j+2) ((w_12_32).getD j (0,0,0)) := by decide
private def w_12_48 : List (ℕ × ℕ × ℕ) := [(586,5,0), (592,2,0), (597,13,3), (603,2,13), (609,3,0), (614,2,0), (620,2,13), (625,2,13), (631,13,3), (636,2,0), (642,2,13), (647,2,13), (652,13,3), (657,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_12_48 : ∀ j : Fin 14, Check 12 (48+j+2) ((w_12_48).getD j (0,0,0)) := by decide
private def w_13_0 : List (ℕ × ℕ × ℕ) := [(136,2,0), (165,2,0), (189,2,9), (211,7,3), (231,3,6), (249,2,10), (266,2,0), (282,3,0), (297,2,0), (311,2,0), (325,2,11), (338,2,11), (351,5,0), (363,2,11), (375,2,0), (386,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_13_0 : ∀ j : Fin 16, Check 13 (0+j+2) ((w_13_0).getD j (0,0,0)) := by decide
private def w_13_16 : List (ℕ × ℕ × ℕ) := [(397,2,0), (408,2,0), (418,2,11), (429,3,7), (439,3,7), (449,2,12), (458,2,0), (468,7,4), (477,2,0), (486,2,0), (495,2,12), (504,2,12), (512,3,0), (521,2,12), (529,2,0), (537,7,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_13_16 : ∀ j : Fin 16, Check 13 (16+j+2) ((w_13_16).getD j (0,0,0)) := by decide
private def w_13_32 : List (ℕ × ℕ × ℕ) := [(545,2,0), (553,2,0), (561,2,12), (569,2,12), (576,7,4), (584,2,12), (591,2,0), (599,5,0), (606,2,0), (613,2,0), (620,5,5), (627,2,13), (634,5,5), (641,2,13), (648,2,0), (654,3,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_13_32 : ∀ j : Fin 16, Check 13 (32+j+2) ((w_13_32).getD j (0,0,0)) := by decide
private def w_13_48 : List (ℕ × ℕ × ℕ) := [(661,2,0), (667,2,0), (674,2,13), (680,2,13), (687,3,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_13_48 : ∀ j : Fin 5, Check 13 (48+j+2) ((w_13_48).getD j (0,0,0)) := by decide
private def w_14_0 : List (ℕ × ℕ × ℕ) := [(152,5,3), (184,2,9), (211,5,4), (236,2,0), (258,2,10), (278,2,0), (297,2,0), (315,2,0), (332,5,4), (348,2,11), (363,2,11), (378,2,0), (392,2,11), (406,2,0), (419,2,0), (432,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_14_0 : ∀ j : Fin 16, Check 14 (0+j+2) ((w_14_0).getD j (0,0,0)) := by decide
private def w_14_16 : List (ℕ × ℕ × ℕ) := [(444,5,5), (456,5,5), (468,2,12), (479,2,0), (491,2,12), (502,2,0), (512,2,0), (523,2,0), (533,3,7), (543,2,12), (553,2,12), (563,2,0), (573,2,12), (582,2,0), (591,2,0), (601,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_14_16 : ∀ j : Fin 16, Check 14 (16+j+2) ((w_14_16).getD j (0,0,0)) := by decide
private def w_14_32 : List (ℕ × ℕ × ℕ) := [(610,5,5), (618,2,12), (627,5,0), (636,2,0), (644,5,5), (653,2,0), (661,2,0), (669,2,0), (677,5,5), (685,2,13), (693,2,13), (701,2,0), (709,2,13), (716,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_14_32 : ∀ j : Fin 14, Check 14 (32+j+2) ((w_14_32).getD j (0,0,0)) := by decide
private def w_15_0 : List (ℕ × ℕ × ℕ) := [(168,2,0), (204,2,0), (234,2,0), (261,2,0), (286,2,0), (308,2,0), (329,2,0), (349,2,0), (368,2,0), (386,2,0), (403,2,0), (419,2,0), (435,2,0), (450,2,0), (465,2,0), (479,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_15_0 : ∀ j : Fin 16, Check 15 (0+j+2) ((w_15_0).getD j (0,0,0)) := by decide
private def w_15_16 : List (ℕ × ℕ × ℕ) := [(493,2,0), (506,2,0), (519,2,0), (532,2,0), (544,2,0), (556,2,0), (568,2,0), (580,2,0), (592,2,0), (603,2,0), (614,2,0), (625,2,0), (635,2,0), (646,2,0), (656,2,0), (666,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_15_16 : ∀ j : Fin 16, Check 15 (16+j+2) ((w_15_16).getD j (0,0,0)) := by decide
private def w_15_32 : List (ℕ × ℕ × ℕ) := [(676,2,0), (686,2,0), (696,2,0), (705,2,0), (715,2,0), (724,2,0), (733,2,0), (742,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_15_32 : ∀ j : Fin 8, Check 15 (32+j+2) ((w_15_32).getD j (0,0,0)) := by decide
private def w_16_0 : List (ℕ × ℕ × ℕ) := [(185,7,3), (225,3,6), (258,13,2), (288,2,0), (315,3,0), (340,7,3), (363,5,4), (385,2,0), (405,3,7), (425,2,11), (444,3,7), (462,2,0), (479,3,7), (496,2,12), (512,5,5), (528,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_16_0 : ∀ j : Fin 16, Check 16 (0+j+2) ((w_16_0).getD j (0,0,0)) := by decide
private def w_16_16 : List (ℕ × ℕ × ℕ) := [(543,3,0), (558,2,12), (572,13,3), (586,2,0), (600,5,5), (613,2,12), (626,3,0), (639,2,0), (652,5,5), (664,2,12), (676,3,8), (688,2,0), (700,3,8), (712,2,13), (723,3,0), (734,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_16_16 : ∀ j : Fin 16, Check 16 (16+j+2) ((w_16_16).getD j (0,0,0)) := by decide
private def w_16_32 : List (ℕ × ℕ × ℕ) := [(745,11,3), (756,2,13), (767,3,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_16_32 : ∀ j : Fin 3, Check 16 (32+j+2) ((w_16_32).getD j (0,0,0)) := by decide
private def w_17_0 : List (ℕ × ℕ × ℕ) := [(202,2,0), (246,3,6), (283,2,0), (315,3,6), (345,2,0), (372,3,0), (398,3,7), (421,2,11), (444,3,0), (465,2,11), (486,3,7), (506,2,0), (525,3,7), (543,2,12), (561,2,12), (578,3,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_17_0 : ∀ j : Fin 16, Check 17 (0+j+2) ((w_17_0).getD j (0,0,0)) := by decide
private def w_17_16 : List (ℕ × ℕ × ℕ) := [(595,2,0), (611,3,0), (627,2,0), (642,7,4), (657,2,0), (672,3,8), (686,3,8), (700,3,0), (714,3,8), (728,2,13), (741,3,0), (754,2,0), (767,3,8), (780,2,13), (792,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_17_16 : ∀ j : Fin 15, Check 17 (16+j+2) ((w_17_16).getD j (0,0,0)) := by decide
private def w_18_0 : List (ℕ × ℕ × ℕ) := [(220,2,9), (268,2,0), (308,5,4), (344,2,0), (376,2,11), (405,2,0), (433,3,7), (459,2,0), (484,19,2), (507,2,0), (530,2,0), (551,2,12), (572,3,7), (592,2,0), (611,2,12), (630,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_18_0 : ∀ j : Fin 16, Check 18 (0+j+2) ((w_18_0).getD j (0,0,0)) := by decide
private def w_18_16 : List (ℕ × ℕ × ℕ) := [(648,2,12), (666,2,0), (683,3,0), (700,2,0), (716,19,3), (732,2,0), (748,5,5), (763,2,0), (778,3,8), (793,2,0), (807,2,0), (822,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_18_16 : ∀ j : Fin 12, Check 18 (16+j+2) ((w_18_16).getD j (0,0,0)) := by decide
private def w_19_0 : List (ℕ × ℕ × ℕ) := [(239,3,0), (290,2,10), (334,2,10), (373,2,0), (408,2,0), (440,2,0), (470,2,0), (498,2,11), (525,5,0), (550,2,12), (574,2,12), (598,2,0), (620,2,0), (642,2,0), (663,2,0), (683,2,12)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_19_0 : ∀ j : Fin 16, Check 19 (0+j+2) ((w_19_0).getD j (0,0,0)) := by decide
private def w_19_16 : List (ℕ × ℕ × ℕ) := [(703,2,12), (722,2,12), (741,5,0), (759,2,0), (777,2,0), (794,2,0), (811,2,0), (828,2,13), (844,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_19_16 : ∀ j : Fin 9, Check 19 (16+j+2) ((w_19_16).getD j (0,0,0)) := by decide
private def w_20_0 : List (ℕ × ℕ × ℕ) := [(258,3,0), (313,2,0), (361,3,6), (402,2,0), (440,7,4), (475,2,11), (507,2,11), (538,2,0), (567,2,12), (594,2,0), (620,7,4), (646,2,0), (670,5,5), (693,2,12), (716,2,12), (738,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_20_0 : ∀ j : Fin 16, Check 20 (0+j+2) ((w_20_0).getD j (0,0,0)) := by decide
private def w_20_16 : List (ℕ × ℕ × ℕ) := [(759,7,4), (780,2,0), (800,3,0), (820,2,0), (839,3,0), (858,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_20_16 : ∀ j : Fin 6, Check 20 (16+j+2) ((w_20_16).getD j (0,0,0)) := by decide
private def w_21_0 : List (ℕ × ℕ × ℕ) := [(277,2,0), (337,2,0), (388,5,4), (433,2,11), (473,3,7), (511,2,0), (546,5,0), (579,2,12), (610,3,0), (639,2,12), (667,2,0), (695,11,3), (721,2,0), (746,2,12), (770,2,0), (794,5,5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_21_0 : ∀ j : Fin 16, Check 21 (0+j+2) ((w_21_0).getD j (0,0,0)) := by decide
private def w_21_16 : List (ℕ × ℕ × ℕ) := [(817,2,0), (839,2,0), (861,2,13), (882,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_21_16 : ∀ j : Fin 4, Check 21 (16+j+2) ((w_21_16).getD j (0,0,0)) := by decide
private def w_22_0 : List (ℕ × ℕ × ℕ) := [(297,7,3), (361,2,10), (416,2,0), (464,2,0), (508,2,11), (548,3,7), (585,3,0), (620,2,0), (654,2,12), (685,2,0), (716,2,12), (745,2,0), (773,5,5), (800,2,0), (826,2,0), (851,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_22_0 : ∀ j : Fin 16, Check 22 (0+j+2) ((w_22_0).getD j (0,0,0)) := by decide
private def w_22_16 : List (ℕ × ℕ × ℕ) := [(876,3,0), (900,2,13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_22_16 : ∀ j : Fin 2, Check 22 (16+j+2) ((w_22_16).getD j (0,0,0)) := by decide
private def w_23_0 : List (ℕ × ℕ × ℕ) := [(317,2,0), (386,2,0), (444,2,0), (496,2,0), (543,2,0), (586,2,0), (626,2,0), (663,2,0), (699,2,0), (733,2,0), (765,2,0), (796,2,0), (826,2,0), (855,2,0), (883,2,0), (910,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_23_0 : ∀ j : Fin 16, Check 23 (0+j+2) ((w_23_0).getD j (0,0,0)) := by decide
private def w_23_16 : List (ℕ × ℕ × ℕ) := [(936,2,0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem c_23_16 : ∀ j : Fin 1, Check 23 (16+j+2) ((w_23_16).getD j (0,0,0)) := by decide

/-- All 1550 admissible parameter pairs with 5≤R≤23 and k<10000
are excluded under the squarefree localization conditions. -/
theorem small_k_impossible {R m k a : ℕ}
    (hR : 5≤R) (hR' : R≤23) (hm : 2≤m) (hk : k=R*((R+1)*m+2)) (hkmax : k<10000)
    (ha : a*(a+1) ≤ 4*(R-1)*k)
    (hF : Squarefree (Phi k R))
    (hloc : ∀ p : ℕ, p.Prime → p ∣ Phi k R →
       ∃ s : ℕ, k < p^s ∧ p^s ≤ k+a+1) : False := by
  subst k
  interval_cases R
  · have hi : m-2 < 331 := by omega
    by_cases h0 : m-2 < 12
    · let j : Fin 12 := ⟨m-2-0,by omega⟩
      have H := c_5_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h12 : m-2 < 13
    · let j : Fin 1 := ⟨m-2-12,by omega⟩
      have H := c_5_12 j
      have he : 12+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h13 : m-2 < 29
    · let j : Fin 16 := ⟨m-2-13,by omega⟩
      have H := c_5_13 j
      have he : 13+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h29 : m-2 < 45
    · let j : Fin 16 := ⟨m-2-29,by omega⟩
      have H := c_5_29 j
      have he : 29+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h45 : m-2 < 47
    · let j : Fin 2 := ⟨m-2-45,by omega⟩
      have H := c_5_45 j
      have he : 45+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h47 : m-2 < 48
    · let j : Fin 1 := ⟨m-2-47,by omega⟩
      have H := c_5_47 j
      have he : 47+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_5_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 67
    · let j : Fin 3 := ⟨m-2-64,by omega⟩
      have H := c_5_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h67 : m-2 < 68
    · let j : Fin 1 := ⟨m-2-67,by omega⟩
      have H := c_5_67 j
      have he : 67+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h68 : m-2 < 84
    · let j : Fin 16 := ⟨m-2-68,by omega⟩
      have H := c_5_68 j
      have he : 68+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h84 : m-2 < 88
    · let j : Fin 4 := ⟨m-2-84,by omega⟩
      have H := c_5_84 j
      have he : 84+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h88 : m-2 < 89
    · let j : Fin 1 := ⟨m-2-88,by omega⟩
      have H := c_5_88 j
      have he : 88+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h89 : m-2 < 99
    · let j : Fin 10 := ⟨m-2-89,by omega⟩
      have H := c_5_89 j
      have he : 89+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h99 : m-2 < 100
    · let j : Fin 1 := ⟨m-2-99,by omega⟩
      have H := c_5_99 j
      have he : 99+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h100 : m-2 < 116
    · let j : Fin 16 := ⟨m-2-100,by omega⟩
      have H := c_5_100 j
      have he : 100+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h116 : m-2 < 123
    · let j : Fin 7 := ⟨m-2-116,by omega⟩
      have H := c_5_116 j
      have he : 116+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h123 : m-2 < 124
    · let j : Fin 1 := ⟨m-2-123,by omega⟩
      have H := c_5_123 j
      have he : 123+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h124 : m-2 < 140
    · let j : Fin 16 := ⟨m-2-124,by omega⟩
      have H := c_5_124 j
      have he : 124+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h140 : m-2 < 156
    · let j : Fin 16 := ⟨m-2-140,by omega⟩
      have H := c_5_140 j
      have he : 140+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h156 : m-2 < 172
    · let j : Fin 16 := ⟨m-2-156,by omega⟩
      have H := c_5_156 j
      have he : 156+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h172 : m-2 < 173
    · let j : Fin 1 := ⟨m-2-172,by omega⟩
      have H := c_5_172 j
      have he : 172+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h173 : m-2 < 189
    · let j : Fin 16 := ⟨m-2-173,by omega⟩
      have H := c_5_173 j
      have he : 173+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h189 : m-2 < 205
    · let j : Fin 16 := ⟨m-2-189,by omega⟩
      have H := c_5_189 j
      have he : 189+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h205 : m-2 < 221
    · let j : Fin 16 := ⟨m-2-205,by omega⟩
      have H := c_5_205 j
      have he : 205+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h221 : m-2 < 237
    · let j : Fin 16 := ⟨m-2-221,by omega⟩
      have H := c_5_221 j
      have he : 221+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h237 : m-2 < 253
    · let j : Fin 16 := ⟨m-2-237,by omega⟩
      have H := c_5_237 j
      have he : 237+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h253 : m-2 < 259
    · let j : Fin 6 := ⟨m-2-253,by omega⟩
      have H := c_5_253 j
      have he : 253+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h259 : m-2 < 260
    · let j : Fin 1 := ⟨m-2-259,by omega⟩
      have H := c_5_259 j
      have he : 259+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h260 : m-2 < 276
    · let j : Fin 16 := ⟨m-2-260,by omega⟩
      have H := c_5_260 j
      have he : 260+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h276 : m-2 < 292
    · let j : Fin 16 := ⟨m-2-276,by omega⟩
      have H := c_5_276 j
      have he : 276+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h292 : m-2 < 308
    · let j : Fin 16 := ⟨m-2-292,by omega⟩
      have H := c_5_292 j
      have he : 292+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h308 : m-2 < 312
    · let j : Fin 4 := ⟨m-2-308,by omega⟩
      have H := c_5_308 j
      have he : 308+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h312 : m-2 < 313
    · let j : Fin 1 := ⟨m-2-312,by omega⟩
      have H := c_5_312 j
      have he : 312+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h313 : m-2 < 316
    · let j : Fin 3 := ⟨m-2-313,by omega⟩
      have H := c_5_313 j
      have he : 313+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h316 : m-2 < 317
    · let j : Fin 1 := ⟨m-2-316,by omega⟩
      have H := c_5_316 j
      have he : 316+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 14 := ⟨m-2-317,by omega⟩
    have H := c_5_317 j
    have he : 317+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 236 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_6_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_6_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_6_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_6_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 80
    · let j : Fin 16 := ⟨m-2-64,by omega⟩
      have H := c_6_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h80 : m-2 < 96
    · let j : Fin 16 := ⟨m-2-80,by omega⟩
      have H := c_6_80 j
      have he : 80+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h96 : m-2 < 112
    · let j : Fin 16 := ⟨m-2-96,by omega⟩
      have H := c_6_96 j
      have he : 96+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h112 : m-2 < 128
    · let j : Fin 16 := ⟨m-2-112,by omega⟩
      have H := c_6_112 j
      have he : 112+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h128 : m-2 < 144
    · let j : Fin 16 := ⟨m-2-128,by omega⟩
      have H := c_6_128 j
      have he : 128+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h144 : m-2 < 160
    · let j : Fin 16 := ⟨m-2-144,by omega⟩
      have H := c_6_144 j
      have he : 144+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h160 : m-2 < 176
    · let j : Fin 16 := ⟨m-2-160,by omega⟩
      have H := c_6_160 j
      have he : 160+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h176 : m-2 < 192
    · let j : Fin 16 := ⟨m-2-176,by omega⟩
      have H := c_6_176 j
      have he : 176+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h192 : m-2 < 208
    · let j : Fin 16 := ⟨m-2-192,by omega⟩
      have H := c_6_192 j
      have he : 192+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h208 : m-2 < 224
    · let j : Fin 16 := ⟨m-2-208,by omega⟩
      have H := c_6_208 j
      have he : 208+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 12 := ⟨m-2-224,by omega⟩
    have H := c_6_224 j
    have he : 224+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 177 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_7_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_7_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_7_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_7_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 80
    · let j : Fin 16 := ⟨m-2-64,by omega⟩
      have H := c_7_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h80 : m-2 < 96
    · let j : Fin 16 := ⟨m-2-80,by omega⟩
      have H := c_7_80 j
      have he : 80+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h96 : m-2 < 112
    · let j : Fin 16 := ⟨m-2-96,by omega⟩
      have H := c_7_96 j
      have he : 96+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h112 : m-2 < 128
    · let j : Fin 16 := ⟨m-2-112,by omega⟩
      have H := c_7_112 j
      have he : 112+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h128 : m-2 < 144
    · let j : Fin 16 := ⟨m-2-128,by omega⟩
      have H := c_7_128 j
      have he : 128+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h144 : m-2 < 160
    · let j : Fin 16 := ⟨m-2-144,by omega⟩
      have H := c_7_144 j
      have he : 144+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h160 : m-2 < 176
    · let j : Fin 16 := ⟨m-2-160,by omega⟩
      have H := c_7_160 j
      have he : 160+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 1 := ⟨m-2-176,by omega⟩
    have H := c_7_176 j
    have he : 176+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 137 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_8_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_8_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_8_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_8_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 80
    · let j : Fin 16 := ⟨m-2-64,by omega⟩
      have H := c_8_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h80 : m-2 < 96
    · let j : Fin 16 := ⟨m-2-80,by omega⟩
      have H := c_8_80 j
      have he : 80+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h96 : m-2 < 112
    · let j : Fin 16 := ⟨m-2-96,by omega⟩
      have H := c_8_96 j
      have he : 96+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h112 : m-2 < 128
    · let j : Fin 16 := ⟨m-2-112,by omega⟩
      have H := c_8_112 j
      have he : 112+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 9 := ⟨m-2-128,by omega⟩
    have H := c_8_128 j
    have he : 128+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 109 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_9_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_9_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_9_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_9_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 80
    · let j : Fin 16 := ⟨m-2-64,by omega⟩
      have H := c_9_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h80 : m-2 < 96
    · let j : Fin 16 := ⟨m-2-80,by omega⟩
      have H := c_9_80 j
      have he : 80+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 13 := ⟨m-2-96,by omega⟩
    have H := c_9_96 j
    have he : 96+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 89 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_10_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_10_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_10_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_10_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h64 : m-2 < 80
    · let j : Fin 16 := ⟨m-2-64,by omega⟩
      have H := c_10_64 j
      have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 9 := ⟨m-2-80,by omega⟩
    have H := c_10_80 j
    have he : 80+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 74 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_11_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_11_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_11_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h48 : m-2 < 64
    · let j : Fin 16 := ⟨m-2-48,by omega⟩
      have H := c_11_48 j
      have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 10 := ⟨m-2-64,by omega⟩
    have H := c_11_64 j
    have he : 64+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 62 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_12_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_12_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_12_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 14 := ⟨m-2-48,by omega⟩
    have H := c_12_48 j
    have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 53 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_13_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_13_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h32 : m-2 < 48
    · let j : Fin 16 := ⟨m-2-32,by omega⟩
      have H := c_13_32 j
      have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 5 := ⟨m-2-48,by omega⟩
    have H := c_13_48 j
    have he : 48+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 46 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_14_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_14_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 14 := ⟨m-2-32,by omega⟩
    have H := c_14_32 j
    have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 40 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_15_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_15_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 8 := ⟨m-2-32,by omega⟩
    have H := c_15_32 j
    have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 35 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_16_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    by_cases h16 : m-2 < 32
    · let j : Fin 16 := ⟨m-2-16,by omega⟩
      have H := c_16_16 j
      have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 3 := ⟨m-2-32,by omega⟩
    have H := c_16_32 j
    have he : 32+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 31 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_17_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 15 := ⟨m-2-16,by omega⟩
    have H := c_17_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 28 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_18_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 12 := ⟨m-2-16,by omega⟩
    have H := c_18_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 25 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_19_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 9 := ⟨m-2-16,by omega⟩
    have H := c_19_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 22 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_20_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 6 := ⟨m-2-16,by omega⟩
    have H := c_20_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 20 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_21_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 4 := ⟨m-2-16,by omega⟩
    have H := c_21_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 18 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_22_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 2 := ⟨m-2-16,by omega⟩
    have H := c_22_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc
  · have hi : m-2 < 17 := by omega
    by_cases h0 : m-2 < 16
    · let j : Fin 16 := ⟨m-2-0,by omega⟩
      have H := c_23_0 j
      have he : 0+(j:ℕ)+2=m := by dsimp [j]; omega
      rw [he] at H
      exact checked_impossible (by unfold candK; omega) ha H hF hloc
    let j : Fin 1 := ⟨m-2-16,by omega⟩
    have H := c_23_16 j
    have he : 16+(j:ℕ)+2=m := by dsimp [j]; omega
    rw [he] at H
    exact checked_impossible (by unfold candK; omega) ha H hF hloc

end BalancedBeta
