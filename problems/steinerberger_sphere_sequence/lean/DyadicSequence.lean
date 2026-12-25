module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic

@[expose] public section


namespace SphereSequence

/-- The two bit-reversed coordinate strings, obtained from the two bits of each
base-four digit, reading the low digit first. -/
def raw (n : ℕ) : ℚ × ℚ :=
  if h : n = 0 then (0,0) else
    (((((n % 4) % 2 : ℕ) : ℚ) + (raw (n/4)).1)/2,
     ((((n % 4) / 2 : ℕ) : ℚ) + (raw (n/4)).2)/2)
termination_by n
decreasing_by omega

@[simp] theorem raw_zero : raw 0 = (0,0) := by rw [raw]; simp

theorem raw_step (n : ℕ) : raw n =
    (((((n % 4) % 2 : ℕ) : ℚ) + (raw (n/4)).1)/2,
     ((((n % 4) / 2 : ℕ) : ℚ) + (raw (n/4)).2)/2) := by
  by_cases hn : n = 0
  · subst n; simp
  · conv_lhs => rw [raw]; simp only [dite_eq_right hn, ite_eq_right hn]

theorem raw_cons (l d : ℕ) (hd : d < 4) : raw (4*l+d) =
    ((((d%2 : ℕ) : ℚ) + (raw l).1)/2, (((d/2 : ℕ) : ℚ) + (raw l).2)/2) := by
  have hm : (4*l+d)%4=d := by omega
  have hv : (4*l+d)/4=l := by omega
  rw [raw_step, hm, hv]

theorem raw_bounds (n : ℕ) : 0 ≤ (raw n).1 ∧ (raw n).1 < 1 ∧
    0 ≤ (raw n).2 ∧ (raw n).2 < 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp
    · have hlt : n/4 < n := by omega
      obtain ⟨h0,h1,h2,h3⟩ := ih (n/4) hlt
      have ha : n % 4 % 2 ≤ 1 := by omega
      have hb : n % 4 / 2 ≤ 1 := by omega
      have ha' : ((n % 4 % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast ha
      have hb' : ((n % 4 / 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hb
      rw [raw_step]
      dsimp
      constructor
      · positivity
      constructor
      · linarith
      constructor
      · positivity
      · linarith

def Dyadic (x : ℚ) : Prop := ∃ m : ℕ, ∃ a : ℤ, x = (a:ℚ)/(2:ℚ)^m

theorem dyadic_int (a : ℤ) : Dyadic (a:ℚ) := ⟨0,a,by simp⟩

theorem dyadic_nat (a : ℕ) : Dyadic (a:ℚ) := ⟨0,(a:ℤ),by simp⟩

theorem dyadic_zero : Dyadic 0 := by simpa using dyadic_int 0

theorem dyadic_half : Dyadic (1/2 : ℚ) := ⟨1,1,by norm_num⟩

theorem dyadic_add {x y : ℚ} (hx : Dyadic x) (hy : Dyadic y) : Dyadic (x+y) := by
  obtain ⟨m,a,rfl⟩ := hx
  obtain ⟨n,b,rfl⟩ := hy
  refine ⟨m+n,a*(2:ℤ)^n+b*(2:ℤ)^m,?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem dyadic_neg {x : ℚ} (hx : Dyadic x) : Dyadic (-x) := by
  obtain ⟨m,a,rfl⟩ := hx
  exact ⟨m,-a,by push_cast; ring⟩

theorem dyadic_sub {x y : ℚ} (hx : Dyadic x) (hy : Dyadic y) : Dyadic (x-y) := by
  simpa [sub_eq_add_neg] using dyadic_add hx (dyadic_neg hy)

theorem dyadic_div_pow {x:ℚ} (hx:Dyadic x) (m:ℕ) : Dyadic (x/(2:ℚ)^m) := by
  obtain ⟨n,a,rfl⟩ := hx
  refine ⟨n+m,a,?_⟩
  rw [div_div, pow_add]

theorem dyadic_div_two {x:ℚ} (hx:Dyadic x) : Dyadic (x/2) := by
  simpa using dyadic_div_pow hx 1

theorem raw_dyadic (n:ℕ) : Dyadic (raw n).1 ∧ Dyadic (raw n).2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n; simpa using dyadic_zero
    · obtain ⟨h1,h2⟩ := ih (n/4) (by omega)
      rw [raw_step]
      exact ⟨dyadic_div_two (dyadic_add (dyadic_nat (n%4%2)) h1),
        dyadic_div_two (dyadic_add (dyadic_nat (n%4/2)) h2)⟩

theorem not_dyadic_third : ¬ Dyadic (1/3 : ℚ) := by
  rintro ⟨m,a,ha⟩
  have he : (2:ℚ)^m=3*(a:ℚ) := by
    have := (div_eq_div_iff (by norm_num : (3:ℚ)≠0) (pow_ne_zero m (by norm_num : (2:ℚ)≠0))).mp ha
    linarith
  have he' : (2:ℤ)^m=3*a := by exact_mod_cast he
  have hdvd : (3:ℤ) ∣ (2:ℤ)^m := ⟨a,he'⟩
  have hh : (3:ℤ) ∣ 2 := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) hdvd
  norm_num at hh

theorem not_dyadic_two_thirds : ¬ Dyadic (2/3:ℚ) := by
  intro h
  apply not_dyadic_third
  have hh := dyadic_div_two h
  convert hh using 1; norm_num

theorem not_dyadic_scaled_third (m:ℕ) : ¬ Dyadic ((2:ℚ)^m/3) := by
  intro h
  apply not_dyadic_third
  have hh := dyadic_div_pow h m
  convert hh using 1; field_simp

/-- A one-dimensional grid shifted within each cell by c. -/
def grid (N:ℕ) (c x:ℚ) : Prop := ∃ i : ℕ, i < N ∧ x = ((i:ℚ)+c)/(N:ℚ)

/-- Exact Cartesian product of shifted grids, on every aligned block. -/
theorem raw_block (l m : ℕ) (z : ℚ×ℚ) :
    (∃ k : ℕ, k < 4^m ∧ raw (l*4^m+k) = z) ↔
    grid (2^m) (raw l).1 z.1 ∧ grid (2^m) (raw l).2 z.2 := by
  induction m generalizing z with
  | zero =>
      simp only [pow_zero, Nat.lt_one_iff, grid, Nat.cast_one, div_one, mul_one]
      constructor
      · rintro ⟨k,rfl,h⟩; rw [add_zero] at h; exact ⟨⟨0,rfl,by simpa using (congrArg Prod.fst h).symm⟩,⟨0,rfl,by simpa using (congrArg Prod.snd h).symm⟩⟩
      · rintro ⟨⟨i,rfl,hi⟩,⟨j,rfl,hj⟩⟩; exact ⟨0,rfl,by rw [add_zero]; exact Prod.ext (by simpa using hi.symm) (by simpa using hj.symm)⟩
  | succ m ih =>
    constructor
    · rintro ⟨k,hk,rfl⟩
      have hkm : k/4 < 4^m := by rw [pow_succ] at hk; omega
      have he : l*4^(m+1)+k=4*(l*4^m+k/4)+k%4 := by
        rw [pow_succ]; have hh := Nat.mod_add_div k 4; calc
          l*(4^m*4)+k = 4*(l*4^m)+k := by ring
          _ = 4*(l*4^m+k/4)+k%4 := by omega
      rw [he, raw_cons _ _ (by omega)]
      obtain ⟨⟨i,hi,hei⟩,⟨j,hj,hej⟩⟩ := (ih _).mp ⟨k/4,hkm,rfl⟩
      have ha : k%4%2 ≤ 1 := by omega
      have hb : k%4/2 ≤ 1 := by omega
      constructor
      · refine ⟨(k%4%2)*2^m+i,?_ ,?_⟩
        · rw [pow_succ]; nlinarith
        · dsimp; rw [hei, pow_succ]; push_cast; field_simp; ring
      · refine ⟨(k%4/2)*2^m+j,?_,?_⟩
        · rw [pow_succ]; nlinarith
        · dsimp; rw [hej,pow_succ]; push_cast; field_simp; ring
    · rintro ⟨⟨i,hi,hiz⟩,⟨j,hj,hjz⟩⟩
      have hp : 0 < 2^m := by positivity
      have hi' : i / 2^m < 2 := by rw [pow_succ] at hi; exact (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hi)
      have hj' : j / 2^m < 2 := by rw [pow_succ] at hj; exact (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using hj)
      let d := i/2^m + 2*(j/2^m)
      have hd : d < 4 := by dsimp [d]; omega
      have hd1 : d%2 = i/2^m := by dsimp [d]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
      have hd2 : d/2 = j/2^m := by dsimp [d]; rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hi', zero_add]
      let z0 : ℚ×ℚ := (((((i%2^m:ℕ):ℚ)+(raw l).1)/((2^m:ℕ):ℚ)), ((((j%2^m:ℕ):ℚ)+(raw l).2)/((2^m:ℕ):ℚ)))
      obtain ⟨k0,hk0,hz0⟩ := (ih z0).mpr ⟨⟨i%2^m,Nat.mod_lt _ hp,rfl⟩,⟨j%2^m,Nat.mod_lt _ hp,rfl⟩⟩
      refine ⟨4*k0+d,?_,?_⟩
      · rw [pow_succ]; omega
      · have he : l*4^(m+1)+(4*k0+d)=4*(l*4^m+k0)+d := by rw [pow_succ]; ring
        rw [he, raw_cons _ _ hd, hz0, hd1, hd2]
        apply Prod.ext
        · dsimp [z0]; rw [hiz,pow_succ]; push_cast; field_simp
          have hh := Nat.mod_add_div i (2^m)
          have hh' : ((i%2^m:ℕ):ℚ)+(2:ℚ)^m*((i/2^m:ℕ):ℚ)=(i:ℚ) := by exact_mod_cast hh
          linarith
        · dsimp [z0]; rw [hjz,pow_succ]; push_cast; field_simp
          have hh := Nat.mod_add_div j (2^m)
          have hh' : ((j%2^m:ℕ):ℚ)+(2:ℚ)^m*((j/2^m:ℕ):ℚ)=(j:ℚ) := by exact_mod_cast hh
          linarith

/-- The first binary digit is recovered from the coordinate in [0,1). -/
private theorem half_digit_inj {a b : ℕ} (ha : a < 2) (hb : b < 2) {x y : ℚ}
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1)
    (he : ((a:ℚ)+x)/2=((b:ℚ)+y)/2) : a=b ∧ x=y := by
  interval_cases a <;> interval_cases b <;> norm_num at he ⊢ <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem raw_eq_of_ge (n : ℕ) : ∀ m ≤ n, raw n=raw m → n=m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hmn he
    by_cases hn : n=0
    · omega
    obtain ⟨hn1,hn2,hn3,hn4⟩ := raw_bounds (n/4)
    obtain ⟨hm1,hm2,hm3,hm4⟩ := raw_bounds (m/4)
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    rw [raw_step n,raw_step m] at he1 he2
    obtain ⟨h1,h2⟩ := half_digit_inj (by omega : n%4%2<2) (by omega : m%4%2<2) ⟨hn1,hn2⟩ ⟨hm1,hm2⟩ he1
    obtain ⟨h3,h4⟩ := half_digit_inj (by omega : n%4/2<2) (by omega : m%4/2<2) ⟨hn3,hn4⟩ ⟨hm3,hm4⟩ he2
    have hq : n/4=m/4 := ih _ (by omega) _ (by omega) (Prod.ext h2 h4)
    omega

theorem raw_injective : Function.Injective raw := by
  intro n m h
  rcases le_total m n with hmn|hnm
  · exact raw_eq_of_ge n m hmn h
  · exact (raw_eq_of_ge m n hnm h.symm).symm

def shift (x:ℚ) : ℚ := Int.fract (x+(1/3:ℚ))
def fold (x:ℚ) : ℚ := 2*min x (1-x)
def folded (x:ℚ) : ℚ := fold (shift x)
def parameter (n:ℕ) : ℚ×ℚ := (folded (raw n).1,folded (raw n).2)

theorem frac_scaled_third_not_dyadic {x:ℚ} (hx:Dyadic x) (m:ℕ) :
    ¬ Dyadic (Int.fract (x+(2:ℚ)^m/3)) := by
  intro h
  let y := x+(2:ℚ)^m/3
  have hy : Dyadic y := by
    change Dyadic (x+(2:ℚ)^m/3)
    rw [← Int.floor_add_fract (x+(2:ℚ)^m/3)]
    exact dyadic_add (dyadic_int _) h
  apply not_dyadic_scaled_third m
  have hy' := dyadic_sub hy hx
  convert hy' using 1
  dsimp [y]; ring

theorem shift_not_dyadic {x:ℚ} (hx:Dyadic x) : ¬ Dyadic (shift x) := by
  simpa [shift] using frac_scaled_third_not_dyadic hx 0

theorem shift_bounds (x:ℚ) : 0 ≤ shift x ∧ shift x < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem shift_interior {x:ℚ} (hx:Dyadic x) : 0<shift x ∧ shift x<1 ∧ shift x≠1/2 := by
  have h := shift_not_dyadic hx
  obtain ⟨h0,h1⟩ := shift_bounds x
  refine ⟨lt_of_le_of_ne h0 ?_,h1,?_⟩
  · intro h'; apply h; rw [← h']; exact dyadic_zero
  · intro h'; apply h; rw [h']; exact dyadic_half

theorem folded_interior {x:ℚ} (hx:Dyadic x) : 0<folded x ∧ folded x<1 := by
  obtain ⟨h0,h1,hn⟩ := shift_interior hx
  unfold folded fold
  rcases le_total (shift x) (1-shift x) with h|h
  · rw [min_eq_left h]; constructor
    · linarith
    · by_contra h'; apply hn; linarith
  · rw [min_eq_right h]; constructor
    · linarith
    · by_contra h'; apply hn; linarith

theorem parameter_interior (n:ℕ) : 0<(parameter n).1 ∧ (parameter n).1<1 ∧
    0<(parameter n).2 ∧ (parameter n).2<1 := by
  obtain ⟨h1,h2⟩ := raw_dyadic n
  exact ⟨(folded_interior h1).1,(folded_interior h1).2,(folded_interior h2).1,(folded_interior h2).2⟩

private theorem fold_eq_cases {x y:ℚ} (h:fold x=fold y) : x=y ∨ x+y=1 := by
  unfold fold at h
  rcases le_total x (1-x) with hx|hx <;> rcases le_total y (1-y) with hy|hy
  · rw [min_eq_left hx,min_eq_left hy] at h; left; linarith
  · rw [min_eq_left hx,min_eq_right hy] at h; right; linarith
  · rw [min_eq_right hx,min_eq_left hy] at h; right; linarith
  · rw [min_eq_right hx,min_eq_right hy] at h; left; linarith

theorem folded_eq_of_dyadic {x y:ℚ} (hx:Dyadic x) (hy:Dyadic y)
    (hxb:0≤x ∧ x<1) (hyb:0≤y ∧ y<1) (he:folded x=folded y) : x=y := by
  rcases fold_eq_cases he with heq|hsum
  · obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp heq
    have hz' : x-y=(z:ℚ) := by linarith
    have hzlo : (-1:ℚ)<(z:ℚ) := by linarith [hxb.1,hyb.2]
    have hzhi : (z:ℚ)<1 := by linarith [hyb.1,hxb.2]
    have hzlo' : (-1:ℤ)<z := by exact_mod_cast hzlo
    have hzhi' : z<1 := by exact_mod_cast hzhi
    have hz0 : z=0 := by omega
    rw [hz0,Int.cast_zero] at hz'; linarith
  · exfalso
    apply not_dyadic_two_thirds
    let a : ℤ := ⌊x+(1/3:ℚ)⌋+⌊y+(1/3:ℚ)⌋+1
    have h : (2/3:ℚ)=(a:ℚ)-x-y := by
      dsimp [a]; push_cast
      unfold shift Int.fract at hsum
      linarith
    rw [h]
    exact dyadic_sub (dyadic_sub (dyadic_int a) hx) hy

theorem parameter_injective : Function.Injective parameter := by
  intro n m h
  obtain ⟨hn1,hn2,hn3,hn4⟩ := raw_bounds n
  obtain ⟨hm1,hm2,hm3,hm4⟩ := raw_bounds m
  obtain ⟨hdn1,hdn2⟩ := raw_dyadic n
  obtain ⟨hdm1,hdm2⟩ := raw_dyadic m
  apply raw_injective
  exact Prod.ext (folded_eq_of_dyadic hdn1 hdm1 ⟨hn1,hn2⟩ ⟨hm1,hm2⟩ (congrArg Prod.fst h))
    (folded_eq_of_dyadic hdn2 hdm2 ⟨hn3,hn4⟩ ⟨hm3,hm4⟩ (congrArg Prod.snd h))

/-- Fractional part shift merely permutes the grid by an integer index. -/
private theorem shift_index (N:ℕ) (hN:0<N) (c:ℚ) (i:ℤ) :
    shift (((i:ℚ)+c)/(N:ℚ)) =
      (((((i+⌊c+(N:ℚ)/3⌋)%(N:ℤ):ℤ):ℚ))+Int.fract (c+(N:ℚ)/3))/(N:ℚ) := by
  let z := c+(N:ℚ)/3
  let p := i+⌊z⌋
  let j := p%(N:ℤ)
  have hj0 : 0≤j := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
  have hj1 : j<(N:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
  have hj0' : 0≤(j:ℚ) := by exact_mod_cast hj0
  have hj1' : (j:ℚ)<(N:ℚ) := by exact_mod_cast hj1
  have hN' : 0<(N:ℚ) := by exact_mod_cast hN
  apply Int.fract_eq_iff.mpr
  change 0≤((j:ℚ)+Int.fract z)/(N:ℚ) ∧ ((j:ℚ)+Int.fract z)/(N:ℚ)<1 ∧ _
  refine ⟨div_nonneg (by positivity) hN'.le,(div_lt_iff₀ hN').mpr ?_,p/(N:ℤ),?_⟩
  · have hh : j+1≤(N:ℤ) := by omega
    have hh' : (j:ℚ)+1≤(N:ℚ) := by exact_mod_cast hh
    linarith [Int.fract_lt_one z]
  · have hdiv := Int.emod_add_ediv_mul p (N:ℤ)
    have hdiv' : (j:ℚ)+((p/(N:ℤ):ℤ):ℚ)*(N:ℚ)=(p:ℚ) := by exact_mod_cast hdiv
    have hfr := Int.floor_add_fract z
    change ((i:ℚ)+c)/(N:ℚ)+1/3-((j:ℚ)+Int.fract z)/(N:ℚ)=((p/(N:ℤ):ℤ):ℚ)
    have hp : (p:ℚ)=(i:ℚ)+(⌊z⌋:ℤ) := by dsimp [p]; push_cast; rfl
    dsimp [z] at hfr
    field_simp
    linarith [hdiv',hfr,hp]

/-- Exact one-dimensional shifted grid. This statement includes both directions,
so the shift does not drop any cell or introduce any extra point. -/
theorem shift_grid (N:ℕ) (hN:0<N) (c x:ℚ) :
    (∃ i : ℕ, i<N ∧ shift (((i:ℚ)+c)/(N:ℚ))=x) ↔
    grid N (Int.fract (c+(N:ℚ)/3)) x := by
  let a := ⌊c+(N:ℚ)/3⌋
  constructor
  · rintro ⟨i,hi,rfl⟩
    let j := ((i:ℤ)+a)%(N:ℤ)
    have hj0 : 0≤j := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
    have hjN : j<(N:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
    have hjcast : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj0
    have hjcast' : (j.toNat:ℚ)=(j:ℚ) := by exact_mod_cast hjcast
    refine ⟨j.toNat,by omega,?_⟩
    simpa [j,a,hjcast'] using shift_index N hN c (i:ℤ)
  · rintro ⟨j,hj,rfl⟩
    let i := ((j:ℤ)-a)%(N:ℤ)
    have hi0 : 0 ≤ i := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
    have hiN : i<(N:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
    have hicast : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi0
    have hicast' : (i.toNat:ℚ)=(i:ℚ) := by exact_mod_cast hicast
    have hmod : (i+a)%(N:ℤ)=(j:ℤ) := by
      dsimp [i]
      rw [Int.emod_add_emod,sub_add_cancel,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)]
    refine ⟨i.toNat,by omega,?_⟩
    rw [hicast']
    simpa [a,hmod] using shift_index N hN c i

/-- The two reflected points in each coarse interval. -/
def foldedGrid (N:ℕ) (d x:ℚ) : Prop :=
  ∃ i : ℕ, i<N ∧ (x=((i:ℚ)+d)/(N:ℚ) ∨ x=((i:ℚ)+1-d)/(N:ℚ))

private theorem fold_grid_left (N:ℕ) (hN:0<N) {i:ℕ} (hi:i<N) {d:ℚ} (hd:0<d ∧ d<1) :
    fold (((i:ℚ)+d)/((N*2:ℕ):ℚ))=((i:ℚ)+d)/(N:ℚ) := by
  have hN' : 0<(N:ℚ) := by exact_mod_cast hN
  have hi' : (i:ℚ)+1≤(N:ℚ) := by exact_mod_cast (show i+1≤N by omega)
  unfold fold
  have h : ((i:ℚ)+d)/((N*2:ℕ):ℚ) ≤ 1-((i:ℚ)+d)/((N*2:ℕ):ℚ) := by
    push_cast
    apply le_of_lt
    have hh : ((i:ℚ)+d)/((N:ℚ)*2)<1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith [hd.2])
    linarith
  rw [min_eq_left h]
  push_cast; ring

private theorem fold_grid_right (N:ℕ) (hN:0<N) {i:ℕ} (hi:N ≤ i) (hi2:i<N*2) {d:ℚ} (hd:0<d ∧ d<1) :
    fold (((i:ℚ)+d)/((N*2:ℕ):ℚ))=((↑(N*2-1-i):ℚ)+1-d)/(N:ℚ) := by
  have hN' : 0<(N:ℚ) := by exact_mod_cast hN
  have hi' : (N:ℚ)≤(i:ℚ) := by exact_mod_cast hi
  unfold fold
  have h : 1-((i:ℚ)+d)/((N*2:ℕ):ℚ) ≤ ((i:ℚ)+d)/((N*2:ℕ):ℚ) := by
    push_cast
    have hh : 1/2<((i:ℚ)+d)/((N:ℚ)*2) := (lt_div_iff₀ (by positivity)).mpr (by linarith [hd.1])
    linarith
  rw [min_eq_right h]
  have he : N*2-1-i+1+i=N*2 := by omega
  have he' : (↑(N*2-1-i):ℚ)+1+(i:ℚ)=(N:ℚ)*2 := by exact_mod_cast he
  push_cast
  field_simp
  linarith

/-- The tent fold maps a fine shifted grid exactly onto two reflected points in
 each coarse interval. -/
theorem fold_grid (N:ℕ) (hN:0<N) (d x:ℚ) (hd:0<d ∧ d<1) :
    (∃ i : ℕ, i<N*2 ∧ fold (((i:ℚ)+d)/((N*2:ℕ):ℚ))=x) ↔ foldedGrid N d x := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i<N
    · exact ⟨i,h,Or.inl (fold_grid_left N hN h hd)⟩
    · exact ⟨N*2-1-i,by omega,Or.inr (fold_grid_right N hN (by omega) hi hd)⟩
  · rintro ⟨j,hj,h|h⟩
    · exact ⟨j,by omega,(fold_grid_left N hN hj hd).trans h.symm⟩
    · refine ⟨N*2-1-j,by omega,?_⟩
      rw [fold_grid_right N hN (by omega) (by omega) hd]
      have he : N*2-1-(N*2-1-j)=j := by omega
      rw [he,h]

/-- The shift amount for a fine grid with 2N points. -/
def delta (N:ℕ) (c:ℚ) : ℚ := Int.fract (c+((N*2:ℕ):ℚ)/3)

theorem delta_interior (m:ℕ) {c:ℚ} (hc:Dyadic c) :
    0<delta (2^m) c ∧ delta (2^m) c<1 ∧ delta (2^m) c≠1/2 := by
  have h : ¬ Dyadic (delta (2^m) c) := by
    simpa [delta,pow_succ] using frac_scaled_third_not_dyadic hc (m+1)
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,Int.fract_lt_one _,?_⟩
  · intro he; apply h; rw [← he]; exact dyadic_zero
  · intro he; apply h; rw [he]; exact dyadic_half

/-- The composition of the shift and fold, as an exact set of coordinates. -/
theorem folded_grid (N:ℕ) (hN:0<N) (c x:ℚ) (hd:0<delta N c ∧ delta N c<1) :
    (∃ i : ℕ, i<N*2 ∧ folded (((i:ℚ)+c)/((N*2:ℕ):ℚ))=x) ↔ foldedGrid N (delta N c) x := by
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hs⟩ := (shift_grid (N*2) (by positivity) c _).mp ⟨i,hi,rfl⟩
    apply (fold_grid N hN _ _ hd).mp
    refine ⟨j,hj,?_⟩
    change shift _ = ((j:ℚ)+delta N c)/((N*2:ℕ):ℚ) at hs
    rw [← hs]
    exact hx
  · intro hx
    obtain ⟨j,hj,hs⟩ := (fold_grid N hN _ _ hd).mpr hx
    obtain ⟨i,hi,ht⟩ := (shift_grid (N*2) (by positivity) c _).mpr ⟨j,hj,rfl⟩
    exact ⟨i,hi,by unfold folded; rw [ht]; exact hs⟩

/-- On every aligned block of size 4^(m+1), the actual folded sequence has
 exactly the product of the two reflected grids of mesh 2^(-m). -/
theorem parameter_block (l m:ℕ) (z:ℚ×ℚ) :
    (∃ k : ℕ, k<4^(m+1) ∧ parameter (l*4^(m+1)+k)=z) ↔
    foldedGrid (2^m) (delta (2^m) (raw l).1) z.1 ∧
      foldedGrid (2^m) (delta (2^m) (raw l).2) z.2 := by
  have hN : 0<2^m := by positivity
  obtain ⟨hdy1,hdy2⟩ := raw_dyadic l
  obtain ⟨hd1,hd2,_⟩ := delta_interior m hdy1
  obtain ⟨he1,he2,_⟩ := delta_interior m hdy2
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨⟨i,hi,hir⟩,⟨j,hj,hjr⟩⟩ := (raw_block l (m+1) _).mp ⟨k,hk,rfl⟩
    rw [pow_succ] at hi hir hj hjr
    exact ⟨(folded_grid _ hN _ _ ⟨hd1,hd2⟩).mp ⟨i,hi,by exact congrArg folded hir.symm⟩,
      (folded_grid _ hN _ _ ⟨he1,he2⟩).mp ⟨j,hj,by exact congrArg folded hjr.symm⟩⟩
  · rintro ⟨hz1,hz2⟩
    obtain ⟨i,hi,hir⟩ := (folded_grid _ hN _ _ ⟨hd1,hd2⟩).mpr hz1
    obtain ⟨j,hj,hjr⟩ := (folded_grid _ hN _ _ ⟨he1,he2⟩).mpr hz2
    rw [← pow_succ] at hi hir hj hjr
    let r : ℚ×ℚ := (((i:ℚ)+(raw l).1)/((2^(m+1):ℕ):ℚ), ((j:ℚ)+(raw l).2)/((2^(m+1):ℕ):ℚ))
    obtain ⟨k,hk,hr⟩ := (raw_block l (m+1) r).mpr ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
    exact ⟨k,hk,by unfold parameter; rw [hr]; exact Prod.ext hir hjr⟩

/-- Coordinate of one of the two reflected points in a specified interval. -/
def node (N i : ℕ) (d:ℚ) (b:Bool) : ℚ := ((i:ℚ)+(if b then d else 1-d))/(N:ℚ)

theorem node_interior (N i:ℕ) (hN:0<N) {d:ℚ} (hd:0<d ∧ d<1) (b:Bool) :
    (i:ℚ)/(N:ℚ)<node N i d b ∧ node N i d b<((i:ℚ)+1)/(N:ℚ) := by
  have hN' : 0<(N:ℚ) := by exact_mod_cast hN
  cases b <;> simp only [node, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> apply (div_lt_div_iff_of_pos_right hN').mpr <;> linarith [hd.1,hd.2]

theorem node_injective (N i : ℕ) (hN:0<N) {d:ℚ} (hd:d≠1/2) : Function.Injective (node N i d) := by
  intro a b h
  have hN0 : (N:ℚ) ≠ 0 := by positivity
  cases a <;> cases b
  · rfl
  · exfalso; apply hd; simp [node] at h; field_simp at h; linarith
  · exfalso; apply hd; simp [node] at h; field_simp at h; linarith
  · rfl

theorem node_reflection (N i:ℕ) (_hN:0<N) (d:ℚ) (b:Bool) :
    node N i d b + node N i d (!b) = 2*((i:ℚ)+1/2)/(N:ℚ) := by
  cases b <;> simp [node] <;> ring

/-- A point in a cell, indexed by its two reflected coordinate choices. -/
def cellPoint (N i j : ℕ) (d e:ℚ) (b:Bool×Bool) : ℚ×ℚ := (node N i d b.1,node N j e b.2)

def inCell (N i j:ℕ) (z:ℚ×ℚ) : Prop :=
    (i:ℚ)/(N:ℚ)<z.1 ∧ z.1<((i:ℚ)+1)/(N:ℚ) ∧
    (j:ℚ)/(N:ℚ)<z.2 ∧ z.2<((j:ℚ)+1)/(N:ℚ)

theorem cellPoint_inCell (N i j:ℕ) (hN:0<N) {d e:ℚ} (hd:0<d ∧ d<1) (he:0<e ∧ e<1) (b:Bool×Bool) :
    inCell N i j (cellPoint N i j d e b) :=
  ⟨(node_interior N i hN hd b.1).1,(node_interior N i hN hd b.1).2,
    (node_interior N j hN he b.2).1,(node_interior N j hN he b.2).2⟩

theorem cellPoint_injective (N i j:ℕ) (hN:0<N) {d e:ℚ} (hd:d≠1/2) (he:e≠1/2) :
    Function.Injective (cellPoint N i j d e) := by
  intro a b h
  exact Prod.ext (node_injective N i hN hd (congrArg Prod.fst h))
    (node_injective N j hN he (congrArg Prod.snd h))

theorem node_grid (N i:ℕ) (hi:i<N) (d:ℚ) (b:Bool) : foldedGrid N d (node N i d b) := by
  cases b
  · exact ⟨i,hi,Or.inr (by simp [node]; ring)⟩
  · exact ⟨i,hi,Or.inl (by simp [node])⟩

private theorem grid_cell_uniq {N i j:ℕ} (hN:0<N) {x:ℚ}
    (hi:(i:ℚ)/(N:ℚ)<x ∧ x<((i:ℚ)+1)/(N:ℚ))
    (hj:(j:ℚ)/(N:ℚ)<x ∧ x<((j:ℚ)+1)/(N:ℚ)) : i=j := by
  have hN' : 0<(N:ℚ) := by exact_mod_cast hN
  have hi' : (i:ℚ)<(j:ℚ)+1 := (div_lt_div_iff_of_pos_right hN').mp (hi.1.trans hj.2)
  have hj' : (j:ℚ)<(i:ℚ)+1 := (div_lt_div_iff_of_pos_right hN').mp (hj.1.trans hi.2)
  have h1 : i<j+1 := by exact_mod_cast hi'
  have h2 : j < i+1 := by exact_mod_cast hj'
  omega

theorem foldedGrid_cell (N i:ℕ) (hN:0<N) {d x:ℚ} (hd:0<d ∧ d<1)
    (hg:foldedGrid N d x) (hi:(i:ℚ)/(N:ℚ)<x ∧ x<((i:ℚ)+1)/(N:ℚ)) :
    ∃ b:Bool, x=node N i d b := by
  obtain ⟨j,hj,hx|hx⟩ := hg
  · have hb : x=node N j d true := by simpa [node] using hx
    have hji := grid_cell_uniq hN hi (hb ▸ node_interior N j hN hd true)
    exact ⟨true,hji ▸ hb⟩
  · have hb : x=node N j d false := by simp [node]; rw [hx]; ring
    have hji := grid_cell_uniq hN hi (hb ▸ node_interior N j hN hd false)
    exact ⟨false,hji ▸ hb⟩

/-- Exact four points in each open cell of each aligned block. -/
theorem parameter_cell (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) (z:ℚ×ℚ) :
    ((∃ k : ℕ, k<4^(m+1) ∧ parameter (l*4^(m+1)+k)=z) ∧ inCell (2^m) i j z) ↔
    ∃ b:Bool×Bool, z=cellPoint (2^m) i j (delta (2^m) (raw l).1) (delta (2^m) (raw l).2) b := by
  have hN : 0<2^m := by positivity
  obtain ⟨hd1,hd2,_⟩ := delta_interior m (raw_dyadic l).1
  obtain ⟨he1,he2,_⟩ := delta_interior m (raw_dyadic l).2
  constructor
  · rintro ⟨hk,hc⟩
    obtain ⟨h1,h2⟩ := (parameter_block l m z).mp hk
    obtain ⟨a,ha⟩ := foldedGrid_cell _ _ hN ⟨hd1,hd2⟩ h1 ⟨hc.1,hc.2.1⟩
    obtain ⟨b,hb⟩ := foldedGrid_cell _ _ hN ⟨he1,he2⟩ h2 ⟨hc.2.2.1,hc.2.2.2⟩
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨(parameter_block l m _).mpr ⟨node_grid _ _ hi _ _,node_grid _ _ hj _ _⟩,
      cellPoint_inCell _ _ _ hN ⟨hd1,hd2⟩ ⟨he1,he2⟩ b⟩

instance (N i j : ℕ) (z : ℚ×ℚ) : Decidable (inCell N i j z) := by
  unfold inCell; infer_instance

/-- An explicit finite set of sample parameters in the cell, proven equal to
 the reflected four-point set. -/
def cellSamples (l m i j:ℕ) : Finset (ℚ×ℚ) :=
  ((Finset.range (4^(m+1))).image (fun k=>parameter (l*4^(m+1)+k))).filter (inCell (2^m) i j)

/-- The four points, viewed as a set rather than a list. -/
def reflectedSamples (l m i j:ℕ) : Finset (ℚ×ℚ) :=
  Finset.univ.image (cellPoint (2^m) i j (delta (2^m) (raw l).1) (delta (2^m) (raw l).2))

theorem cellSamples_eq (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    cellSamples l m i j=reflectedSamples l m i j := by
  ext z
  simp only [cellSamples,reflectedSamples,Finset.mem_filter,Finset.mem_image,Finset.mem_range,Finset.mem_univ,true_and]
  rw [parameter_cell l m i j hi hj z]
  constructor
  · rintro ⟨b,hb⟩; exact ⟨b,hb.symm⟩
  · rintro ⟨b,hb⟩; exact ⟨b,hb.symm⟩

theorem cellSamples_card (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    (cellSamples l m i j).card=4 := by
  rw [cellSamples_eq l m i j hi hj,reflectedSamples,Finset.card_image_of_injective]
  · decide
  · exact cellPoint_injective _ _ _ (by positivity) (delta_interior m (raw_dyadic l).1).2.2
      (delta_interior m (raw_dyadic l).2).2.2

/-- Reflection through the cell's parameter midpoint. -/
theorem cellPoint_reflection (N i j:ℕ) (hN:0<N) (d e:ℚ) (b:Bool×Bool) :
    (cellPoint N i j d e b).1+(cellPoint N i j d e (!b.1,!b.2)).1=2*((i:ℚ)+1/2)/(N:ℚ) ∧
    (cellPoint N i j d e b).2+(cellPoint N i j d e (!b.1,!b.2)).2=2*((j:ℚ)+1/2)/(N:ℚ) :=
  ⟨node_reflection N i hN d b.1,node_reflection N j hN e b.2⟩

open scoped BigOperators

theorem cellSamples_first_moment (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    (∑ z ∈ cellSamples l m i j, z.1) = 4*((i:ℚ)+1/2)/((2^m:ℕ):ℚ) ∧
    (∑ z ∈ cellSamples l m i j, z.2) = 4*((j:ℚ)+1/2)/((2^m:ℕ):ℚ) := by
  rw [cellSamples_eq l m i j hi hj,reflectedSamples]
  have hinj := cellPoint_injective (2^m) i j (by positivity) (delta_interior m (raw_dyadic l).1).2.2
    (delta_interior m (raw_dyadic l).2).2.2
  constructor <;> rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] <;>
    simp [Fintype.sum_prod_type, cellPoint,node] <;> ring

#print axioms raw_block
#print axioms parameter_injective
#print axioms parameter_interior
#print axioms parameter_block
#print axioms cellSamples_card
#print axioms cellPoint_reflection
#print axioms cellSamples_first_moment
/-- The actual local indices (not just the image points) in a particular cell. -/
def cellIndices (l m i j:ℕ) : Finset ℕ :=
  (Finset.range (4^(m+1))).filter (fun k => inCell (2^m) i j (parameter (l*4^(m+1)+k)))

theorem blockMap_injective (l m:ℕ) : Function.Injective (fun k:ℕ=>parameter (l*4^(m+1)+k)) := by
  intro a b h
  have he := parameter_injective h
  omega

theorem cellIndices_image (l m i j:ℕ) :
    (cellIndices l m i j).image (fun k=>parameter (l*4^(m+1)+k))=cellSamples l m i j := by
  ext z
  simp only [cellIndices,cellSamples,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨k,⟨hk,hc⟩,rfl⟩; exact ⟨⟨k,hk,rfl⟩,hc⟩
  · rintro ⟨⟨k,hk,rfl⟩,hc⟩; exact ⟨k,⟨hk,hc⟩,rfl⟩

theorem cellIndices_card (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    (cellIndices l m i j).card=4 := by
  calc
    _ = ((cellIndices l m i j).image (fun k=>parameter (l*4^(m+1)+k))).card :=
      (Finset.card_image_of_injective _ (blockMap_injective l m)).symm
    _ = 4 := by rw [cellIndices_image,cellSamples_card l m i j hi hj]

theorem cellIndices_first_moment (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    (∑ k ∈ cellIndices l m i j, (parameter (l*4^(m+1)+k)).1) = 4*((i:ℚ)+1/2)/((2^m:ℕ):ℚ) ∧
    (∑ k ∈ cellIndices l m i j, (parameter (l*4^(m+1)+k)).2) = 4*((j:ℚ)+1/2)/((2^m:ℕ):ℚ) := by
  have h := cellSamples_first_moment l m i j hi hj
  rw [← cellIndices_image] at h
  have hinj := blockMap_injective l m
  rw [Finset.sum_image (fun _ _ _ _ h=>hinj h),Finset.sum_image (fun _ _ _ _ h=>hinj h)] at h
  exact h

private theorem foldedGrid_has_cell {N:ℕ} (hN:0<N) {d x:ℚ} (hd:0<d ∧ d<1) (hg:foldedGrid N d x) :
    ∃ i<N, (i:ℚ)/(N:ℚ)<x ∧ x<((i:ℚ)+1)/(N:ℚ) := by
  obtain ⟨i,hi,hx|hx⟩ := hg
  · refine ⟨i,hi,?_⟩; rw [hx]; simpa [node] using node_interior N i hN hd true
  · refine ⟨i,hi,?_⟩; have h : x=node N i d false := by simp [node]; rw [hx]; ring
    rw [h]; exact node_interior N i hN hd false

/-- Every sample belongs to exactly one coarse open cell; no points are lost
 on the cell boundary (including the boundary of the full unit square). -/
theorem aligned_block_cell_unique (l m k:ℕ) (hk:k<4^(m+1)) :
    ∃! ij : ℕ×ℕ, ij.1<2^m ∧ ij.2<2^m ∧ inCell (2^m) ij.1 ij.2 (parameter (l*4^(m+1)+k)) := by
  let z := parameter (l*4^(m+1)+k)
  obtain ⟨h1,h2⟩ := (parameter_block l m z).mp ⟨k,hk,rfl⟩
  have hN : 0<2^m := by positivity
  obtain ⟨hd1,hd2,_⟩ := delta_interior m (raw_dyadic l).1
  obtain ⟨he1,he2,_⟩ := delta_interior m (raw_dyadic l).2
  obtain ⟨i,hi,hix⟩ := foldedGrid_has_cell hN ⟨hd1,hd2⟩ h1
  obtain ⟨j,hj,hjy⟩ := foldedGrid_has_cell hN ⟨he1,he2⟩ h2
  refine ⟨(i,j),⟨hi,hj,hix.1,hix.2,hjy.1,hjy.2⟩,?_⟩
  intro ab hab
  exact Prod.ext (grid_cell_uniq hN ⟨hab.2.2.1,hab.2.2.2.1⟩ hix)
    (grid_cell_uniq hN ⟨hab.2.2.2.2.1,hab.2.2.2.2.2⟩ hjy)

/-- The same explicit parameters as real pairs, for use by the equal-area charts. -/
def asReal (z:ℚ×ℚ) : ℝ×ℝ := ((z.1:ℝ),(z.2:ℝ))
def parameterReal (k:ℕ) : ℝ×ℝ := asReal (parameter k)

theorem asReal_injective : Function.Injective asReal := by
  intro a b h
  apply Prod.ext
  · have h' := congrArg Prod.fst h
    change (a.1:ℝ)=(b.1:ℝ) at h'
    exact_mod_cast h'
  · have h' := congrArg Prod.snd h
    change (a.2:ℝ)=(b.2:ℝ) at h'
    exact_mod_cast h'

theorem parameterReal_injective : Function.Injective parameterReal :=
  asReal_injective.comp parameter_injective

theorem parameterReal_interior (n:ℕ) : 0<(parameterReal n).1 ∧ (parameterReal n).1<1 ∧
    0<(parameterReal n).2 ∧ (parameterReal n).2<1 := by
  obtain ⟨h1,h2,h3,h4⟩ := parameter_interior n
  change 0<((parameter n).1:ℝ) ∧ ((parameter n).1:ℝ)<1 ∧ 0<((parameter n).2:ℝ) ∧ ((parameter n).2:ℝ)<1
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

def inCellReal (N i j:ℕ) (z:ℝ×ℝ) : Prop :=
    (i:ℝ)/(N:ℝ)<z.1 ∧ z.1<((i:ℝ)+1)/(N:ℝ) ∧
    (j:ℝ)/(N:ℝ)<z.2 ∧ z.2<((j:ℝ)+1)/(N:ℝ)

theorem inCell_asReal_iff (N i j:ℕ) (z:ℚ×ℚ) : inCellReal N i j (asReal z) ↔ inCell N i j z := by
  have h1 : (((i:ℚ)/(N:ℚ):ℚ):ℝ)=(i:ℝ)/(N:ℝ) := by push_cast; rfl
  have h2 : ((((i:ℚ)+1)/(N:ℚ):ℚ):ℝ)=((i:ℝ)+1)/(N:ℝ) := by push_cast; rfl
  have h3 : (((j:ℚ)/(N:ℚ):ℚ):ℝ)=(j:ℝ)/(N:ℝ) := by push_cast; rfl
  have h4 : ((((j:ℚ)+1)/(N:ℚ):ℚ):ℝ)=((j:ℝ)+1)/(N:ℝ) := by push_cast; rfl
  change (i:ℝ)/(N:ℝ)<(z.1:ℝ) ∧ (z.1:ℝ)<((i:ℝ)+1)/(N:ℝ) ∧ (j:ℝ)/(N:ℝ)<(z.2:ℝ) ∧ (z.2:ℝ)<((j:ℝ)+1)/(N:ℝ) ↔ _
  rw [← h1,← h2,← h3,← h4]
  simp only [Rat.cast_lt, inCell]

theorem mem_cellIndices_real (l m i j k:ℕ) :
    k∈cellIndices l m i j ↔ k<4^(m+1) ∧ inCellReal (2^m) i j (parameterReal (l*4^(m+1)+k)) := by
  simp only [cellIndices, Finset.mem_filter, Finset.mem_range, parameterReal,inCell_asReal_iff]

theorem aligned_block_real_cell_unique (l m k:ℕ) (hk:k<4^(m+1)) :
    ∃! ij : ℕ×ℕ, ij.1<2^m ∧ ij.2<2^m ∧ inCellReal (2^m) ij.1 ij.2 (parameterReal (l*4^(m+1)+k)) := by
  simpa only [parameterReal,inCell_asReal_iff] using aligned_block_cell_unique l m k hk

theorem cellIndices_real_first_moment (l m i j:ℕ) (hi:i<2^m) (hj:j<2^m) :
    (∑ k ∈ cellIndices l m i j, (parameterReal (l*4^(m+1)+k)).1) = 4*((i:ℝ)+1/2)/((2^m:ℕ):ℝ) ∧
    (∑ k ∈ cellIndices l m i j, (parameterReal (l*4^(m+1)+k)).2) = 4*((j:ℝ)+1/2)/((2^m:ℕ):ℝ) := by
  obtain ⟨h1,h2⟩ := cellIndices_first_moment l m i j hi hj
  constructor
  · have h := congrArg (fun x:ℚ=>(x:ℝ)) h1
    push_cast at h
    simpa [parameterReal,asReal,Nat.cast_pow] using h
  · have h := congrArg (fun x:ℚ=>(x:ℝ)) h2
    push_cast at h
    simpa [parameterReal,asReal,Nat.cast_pow] using h

#print axioms cellIndices_card
#print axioms aligned_block_cell_unique
#print axioms parameterReal_injective
#print axioms parameterReal_interior
#print axioms aligned_block_real_cell_unique
#print axioms cellIndices_real_first_moment
end SphereSequence
