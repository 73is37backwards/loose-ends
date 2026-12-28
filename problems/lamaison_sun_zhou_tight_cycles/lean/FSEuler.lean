module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECPairProjection
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle
open scoped BigOperators

theorem fs_sharp_endpoint (t : ℝ) (ht : t=199/200 ∨ t=201/200) :
    t ≤ (999999/1000000:ℝ)*Real.exp ((1-1/1000000000000)*t-1) := by
  let x := ((1-1/1000000000000:ℝ)*t-1)/10
  have hx : 0≤1+x := by rcases ht with rfl|rfl <;> norm_num [x]
  have HP := pow_le_pow_left₀ hx (show 1+x≤Real.exp x by linarith [Real.add_one_le_exp x]) 10
  rw [←Real.exp_nat_mul] at HP
  have he : (10:ℝ)*x=(1-1/1000000000000)*t-1 := by dsimp [x]; ring
  norm_num only [Nat.cast_ofNat] at HP
  rw [he] at HP
  have hnum : t≤(999999/1000000:ℝ)*(1+x)^10 := by
    rcases ht with rfl|rfl <;> norm_num [x]
  exact hnum.trans (mul_le_mul_of_nonneg_left HP (by norm_num))

theorem fs_sharp_range (t : ℝ)
    (ht : (999999/1000000:ℝ)<t*Real.exp (1-(1-1/1000000000000)*t)) :
    (199/200:ℝ)<t ∧ t<201/200 := by
  let c : ℝ := 1-1/1000000000000
  change (999999/1000000:ℝ)<t*Real.exp (1-c*t) at ht
  constructor
  · by_contra! h
    let d := (199/200:ℝ)-t
    have hd : 0≤d := by dsimp [d]; linarith
    have H := Real.add_one_le_exp (-c*d)
    have h1 : t ≤ (199/200:ℝ)*Real.exp (-c*d) := by
      have hh : (199/200:ℝ)*c≤1 := by norm_num [c]
      have hp := mul_le_mul_of_nonneg_right hh hd
      dsimp [d] at *
      nlinarith
    have HH := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1-c*t))
    rw [mul_assoc, ←Real.exp_add, show -c*d+(1-c*t)=1-c*(199/200) by dsimp [d]; ring] at HH
    have HE := fs_sharp_endpoint (199/200) (Or.inl rfl)
    change (199/200:ℝ)≤(999999/1000000)*Real.exp (c*(199/200)-1) at HE
    have HEE := mul_le_mul_of_nonneg_right HE (Real.exp_nonneg (1-c*(199/200)))
    rw [mul_assoc, ←Real.exp_add, show c*(199/200)-1+(1-c*(199/200))=0 by ring,Real.exp_zero,mul_one] at HEE
    exact (not_lt_of_ge (HH.trans HEE)) ht
  · by_contra! h
    let d := t-(201/200:ℝ)
    have hd : 0≤d := by dsimp [d]; linarith
    have H := Real.add_one_le_exp (c*d)
    have h1 : t ≤ (201/200:ℝ)*Real.exp (c*d) := by
      have hh : 1≤(201/200:ℝ)*c := by norm_num [c]
      have hp := mul_le_mul_of_nonneg_right hh hd
      dsimp [d] at *
      nlinarith
    have HH := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (1-c*t))
    rw [mul_assoc, ←Real.exp_add, show c*d+(1-c*t)=1-c*(201/200) by dsimp [d]; ring] at HH
    have HE := fs_sharp_endpoint (201/200) (Or.inr rfl)
    change (201/200:ℝ)≤(999999/1000000)*Real.exp (c*(201/200)-1) at HE
    have HEE := mul_le_mul_of_nonneg_right HE (Real.exp_nonneg (1-c*(201/200)))
    rw [mul_assoc, ←Real.exp_add, show c*(201/200)-1+(1-c*(201/200))=0 by ring,Real.exp_zero,mul_one] at HEE
    exact (not_lt_of_ge (HH.trans HEE)) ht

theorem fs_t_from_q (k m : ℕ) (hm : (1-1/1000000000000:ℝ)*(k:ℝ)≤ (m:ℝ))
    (a q : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (hq : Real.exp (-1)-1/1000000000000<(k:ℝ)*q)
    (hq2 : q≤a*(1-a)^m) :
    (199/200:ℝ)<(k:ℝ)*a ∧ (k:ℝ)*a<201/200 := by
  have HP := pow_le_pow_left₀ (show 0≤1-a by linarith)
    (show 1-a≤Real.exp (-a) by linarith [Real.add_one_le_exp (-a)]) m
  rw [←Real.exp_nat_mul] at HP
  have HP' : (1-a)^m≤Real.exp (-(1-1/1000000000000)*((k:ℝ)*a)) :=
    HP.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hm ha]))
  have H := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg k)
  rw [←mul_assoc] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left HP' (show 0≤(k:ℝ)*a by positivity))
  apply fs_sharp_range
  have HL := mul_lt_mul_of_pos_right (hq.trans_le H') (Real.exp_pos 1)
  rw [mul_assoc,←Real.exp_add,show -(1-1/1000000000000:ℝ)*((k:ℝ)*a)+1=1-(1-1/1000000000000)*((k:ℝ)*a) by ring] at HL
  have he : Real.exp (-1)*Real.exp 1=1 := by rw [←Real.exp_add]; norm_num
  have hnum : Real.exp 1<3 := by linarith [Real.exp_one_lt_d9]
  rw [sub_mul,he] at HL
  linarith

theorem fs_projection_power (k m : ℕ) (hk : 10000000000≤k)
    (hm : (1-1/1000000000000:ℝ)*(k:ℝ)≤ (m:ℝ))
    (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (ht : (199/200:ℝ)<(k:ℝ)*a) :
    (1-a)^(m-2)≤Real.exp (-9949/10000) := by
  have hkr : (10000000000:ℝ)≤k := by exact_mod_cast hk
  have hmr : (2:ℝ)≤ m := by linarith
  have hmn : 2≤ m := by exact_mod_cast hmr
  have hC : ((m-2:ℕ):ℝ)=(m:ℝ)-2 := by rw [Nat.cast_sub hmn]; norm_num
  have hA : (99999/100000:ℝ)*(k:ℝ)≤(m:ℝ)-2 := by linarith
  have hB := mul_le_mul_of_nonneg_right hA ha
  have HP := pow_le_pow_left₀ (show 0≤1-a by linarith)
    (show 1-a≤Real.exp (-a) by linarith [Real.add_one_le_exp (-a)]) (m-2)
  rw [←Real.exp_nat_mul,hC] at HP
  exact HP.trans (Real.exp_le_exp.mpr (by nlinarith))

theorem fs_projection_margin :
    (99/100:ℝ)*Real.exp (-9949/10000) < Real.exp (-1)-3/1000000000000 := by
  have H := Real.add_one_le_exp (-51/10000)
  have HG : (99/100:ℝ)<Real.exp (-51/10000)-1/1000000000 := by linarith
  have HH := mul_lt_mul_of_pos_right HG (Real.exp_pos (-9949/10000))
  rw [sub_mul,←Real.exp_add, show (-51/10000:ℝ)+(-9949/10000)=-1 by ring] at HH
  have Hlow : (1/10:ℝ)<Real.exp (-9949/10000) := by
    have HH' : Real.exp (-1)≤Real.exp (-9949/10000) := Real.exp_le_exp.mpr (by norm_num)
    have Hnum : (1/10:ℝ)<Real.exp (-1) := by
      rw [Real.exp_neg,←one_div]
      apply (div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)).2
      linarith [Real.exp_one_lt_d9]
    exact Hnum.trans_le HH'
  linarith


theorem fs_deficit_margin (k : ℕ) (hk : 10000000000≤k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hlt : (199/200:ℝ)<(k:ℝ)*a)
    (hgt : (k:ℝ)*a<201/200) :
    (1/10:ℝ)<(k:ℝ)*(a*(1-a)^(k-2)) ∧ (95/100:ℝ)*(1-a)>9/10 := by
  let Q : ℕ := (k+2)/3
  have hQ : k-2≤3*Q := by dsimp [Q]; omega
  have hQ' : 3*Q≤k+2 := by dsimp [Q]; omega
  have hQR : (3:ℝ)*(Q:ℝ)≤(k:ℝ)+2 := by exact_mod_cast hQ'
  have hkR : (10000000000:ℝ)≤k := by exact_mod_cast hk
  have haz : a<1/1000 := by
    apply lt_of_mul_lt_mul_left (a := (k:ℝ)) _ (by positivity)
    linarith
  have H := mul_le_mul_of_nonneg_right hQR ha
  have HH := one_add_mul_le_pow (show (-2:ℝ)≤ -a by linarith) Q
  have HL : (13/20:ℝ)≤(1-a)^Q := by
    rw [←sub_eq_add_neg] at HH
    linarith
  have HP : (13/20:ℝ)^3≤(1-a)^(k-2) := calc
    _ ≤ ((1-a)^Q)^3 := pow_le_pow_left₀ (by norm_num) HL 3
    _ = (1-a)^(3*Q) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hQ
  have HR := mul_le_mul hlt.le HP (by positivity) (by positivity : 0≤(k:ℝ)*a)
  constructor <;> nlinarith

theorem fs_deficit_payment {b k : ℕ} (hs : fsSlab b k) (a : ℝ)
    (ha : 0≤a) (ha1 : a≤1) (hlt : (199/200:ℝ)<(k:ℝ)*a)
    (hgt : (k:ℝ)*a<201/200) :
    3*fsEps b k < (5/100:ℝ)*(a*(1-a)^(k-2)) ∧ (95/100:ℝ)*(1-a)>9/10 := by
  have H := fs_deficit_margin k (fs_k_large hs) a ha ha1 hlt hgt
  have E := fs_loss hs
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0<k by have hk := fs_k_large hs; omega)
  refine ⟨?_,H.2⟩
  apply lt_of_mul_lt_mul_left (a := (k:ℝ)) _ hk.le
  nlinarith [H.1,E]

variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem fs_mass_bound
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (last : Fin k) (J : Finset (Fin k)) (hlast : last∉J)
    (hsep : ∀ i∈J, Disjoint (projection K i) (projection K last)) :
    mass w K ≤ colorMass w (projection K last)*(1-colorMass w (projection K last))^J.card := by
  let Q := insert last J
  have hQ : ∀ i∈J,colorMass w (projection K i)≤1-colorMass w (projection K last) := by
    intro i hi
    exact colorMass_le_one_sub_of_disjoint hw (hsep i hi)
  have H := mass_le_restricted_prod hw K Q (projection K) (fun t ht i _ => projection_mem ht i)
  change mass w K≤∏ i∈insert last J,colorMass w (projection K i) at H
  rw [Finset.prod_insert hlast] at H
  have HP : (∏ i∈J,colorMass w (projection K i))≤(1-colorMass w (projection K last))^J.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => colorMass_nonneg hw _) hQ
  exact H.trans (mul_le_mul_of_nonneg_left HP (colorMass_nonneg hw _))

theorem fs_fiber_large
    {w : C→ℝ} (hw : weightOK w) (T K : Finset (Tuple k C)) (hKT : K⊆T)
    (last : Fin k) (J : Finset (Fin k)) (hlast : last∉J)
    (hJcard : (1-1/1000000000000:ℝ)*(k:ℝ)≤J.card)
    (hsep : ∀ i∈J, Disjoint (projection K i) (projection K last))
    (eps : ℝ) (hloss : ∀ i c, fiberMass w i c (T\K)≤eps)
    (hp : Real.exp (-1)-1/1000000000000 < (k:ℝ)*(mass w T-eps))
    (htUpper : (k:ℝ)*colorMass w (projection K last)<201/200)
    (hEuler : ∀ c ∈ projection K last, ∑ i, fiberMass w i c T = (k:ℝ)*mass w T)
    (c : C) (hc : c ∈ projection K last) :
    Real.exp (-1)-3/1000000000000<fiberMass w last c K := by
  classical
  let A := projection K last
  let a := colorMass w A
  let S := (Finset.univ : Finset (Fin k)).erase last
  let E := S\J
  have ha0 : 0≤a := colorMass_nonneg hw _
  have hJS : J⊆S := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he; exact hlast (he ▸ hi)
  have hScard : S.card=k-1 := by simp [S]
  have hEcard : E.card=k-1-J.card := by
    dsimp [E]
    rw [Finset.card_sdiff_of_subset hJS,hScard]
  have hEbound : (E.card:ℝ)≤(k:ℝ)/1000000000000 := by
    have H := Finset.card_le_card hJS
    rw [hScard] at H
    have H' : (J.card:ℝ)+(E.card:ℝ)≤k := by
      exact_mod_cast (show J.card+E.card≤k by omega)
    linarith
  have hz : ∀ i∈J, fiberMass w i c K=0 := by
    intro i hi
    apply fiberMass_eq_zero_of_notMem_projection
    intro hi'
    exact (Finset.disjoint_left.mp (hsep i hi) hi' hc)
  have hE : ∀ i∈E, fiberMass w i c K≤a := by
    intro i hi
    have hin : i∉({last}:Finset (Fin k)) := by
      simpa using (Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1).1
    have H := fiberMass_le_restricted_prod hw K {last} (projection K) i c hin
      (fun t ht j _ => projection_mem ht j)
    simpa [a,A] using H
  have hL' : ∀ i : Fin k, fiberMass w i c T - fiberMass w i c K≤eps := by
    intro i
    rw [←fiberMass_sdiff w i c hKT]
    exact hloss i c
  have hsumL := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hL' i
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hsumL
  have hsumE : ∑ i∈E, fiberMass w i c K≤(201/200/1000000000000:ℝ) := by
    calc
      _ ≤ ∑ i∈E,a := Finset.sum_le_sum fun i hi => hE i hi
      _ = (E.card:ℝ)*a := by simp
      _ ≤ _ := by
        have H' := mul_le_mul_of_nonneg_right hEbound ha0
        change (k:ℝ)*a<201/200 at htUpper
        nlinarith
  have hsumK : (∑ i, fiberMass w i c K) =
      fiberMass w last c K + ∑ i∈E, fiberMass w i c K := by
    rw [←Finset.add_sum_erase Finset.univ (fun i => fiberMass w i c K) (Finset.mem_univ last)]
    congr 1
    symm
    apply Finset.sum_subset (fun i hi => (Finset.mem_sdiff.mp hi).1)
    intro i hi hnot
    apply hz i
    by_contra hn
    exact hnot (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  rw [hEuler c hc,hsumK] at hsumL
  linarith

theorem fs_pair_projection_large
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (last : Fin k) (J : Finset (Fin k)) (hlast : last∉J)
    (hsep : ∀ j∈J, Disjoint (projection K j) (projection K last))
    (c : C) (hMass : Real.exp (-1)-3/1000000000000<fiberMass w last c K)
    (hPower : (1-colorMass w (projection K last))^(J.card-2)≤Real.exp (-9949/10000))
    (i j : Fin k) (hi : i≠last) (hj : j≠last) (hij : i≠j) :
    (99/100:ℝ)<pairMass w (pairProjection (K.filter (fun t=>t last=c)) i j) := by
  classical
  let Kc := K.filter (fun t => t last=c)
  let J' := (J.erase i).erase j
  let b := 1-colorMass w (projection K last)
  have hb0 : 0≤b := by dsimp [b]; linarith [colorMass_le_one hw (projection K last)]
  have hb1 : b≤1 := by dsimp [b]; linarith [colorMass_nonneg hw (projection K last)]
  have hJ'J : J'⊆J := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hJi : i∉J' := by
    intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hJj : j∉J' := by simp [J']
  have hJl : last∉J' := fun h => hlast (hJ'J h)
  have hJ'card : J.card-2≤J'.card := by
    have H1 := Finset.pred_card_le_card_erase (s := J) (a := i)
    have H2 := Finset.pred_card_le_card_erase (s := J.erase i) (a := j)
    change J.card-2≤((J.erase i).erase j).card
    omega
  have hJbound : ∀ l∈J',colorMass w (projection K l)≤b := by
    intro l hl
    apply colorMass_le_one_sub_of_disjoint hw
    exact hsep _ (hJ'J hl)
  have H := fiber_pair_bound hw Kc i j last c hi hj hij J' hJi hJj hJl
    (projection K) (fun t ht l _ => projection_mem (Finset.mem_filter.mp ht).1 l)
  have hprod : (∏ l∈J',colorMass w (projection K l)) ≤ b^J'.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun l _ => colorMass_nonneg hw _) hJbound
  have hprod' := hprod.trans (pow_le_pow_of_le_one hb0 hb1 hJ'card)
  have hprod'' : (∏ l∈J',colorMass w (projection K l)) ≤ Real.exp (-9949/10000) := hprod'.trans hPower
  by_contra! hs
  change pairMass w (pairProjection Kc i j)≤99/100 at hs
  have HH := mul_le_mul hs hprod''
    (Finset.prod_nonneg (fun l _ => colorMass_nonneg hw _)) (by norm_num)
  rw [fiber_proj_slice w K last c] at H
  linarith [fs_projection_margin]

theorem fs_single_projection_large
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (last : Fin k) (J : Finset (Fin k)) (hlast : last∉J)
    (hsep : ∀ j∈J, Disjoint (projection K j) (projection K last))
    (c : C) (hMass : Real.exp (-1)-3/1000000000000<fiberMass w last c K)
    (hPower : (1-colorMass w (projection K last))^(J.card-2)≤Real.exp (-9949/10000))
    (i : Fin k) (hi : i≠last) :
    (99/100:ℝ)<colorMass w (projection (K.filter (fun t=>t last=c)) i) := by
  classical
  let Kc := K.filter (fun t => t last=c)
  let J' := J.erase i
  let b := 1-colorMass w (projection K last)
  let A := fun l : Fin k => if l=i then projection Kc i else projection K l
  have hb0 : 0≤b := by dsimp [b]; linarith [colorMass_le_one hw (projection K last)]
  have hb1 : b≤1 := by dsimp [b]; linarith [colorMass_nonneg hw (projection K last)]
  have hJ'last : last∉J' := fun h => hlast (Finset.mem_of_mem_erase h)
  have hJ'i : i∉J' := by simp [J']
  have hJ'card : J.card-2≤J'.card := by
    have H := Finset.pred_card_le_card_erase (s := J) (a := i)
    change J.card-2≤(J.erase i).card
    omega
  have hJbound : ∀ l∈J',colorMass w (projection K l)≤b := by
    intro l hl
    apply colorMass_le_one_sub_of_disjoint hw
    exact hsep _ (Finset.mem_of_mem_erase hl)
  have hs : ∀ t∈Kc,∀ l∈insert i J',t l∈A l := by
    intro t ht l hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · simpa [A] using projection_mem ht _
    · have hli : l≠i := (Finset.mem_erase.mp hl).1
      simpa [A,hli] using projection_mem (Finset.mem_filter.mp ht).1 l
  have hn : last∉insert i J' := by simp [hi.symm,hJ'last]
  have H := fiberMass_le_restricted_prod hw Kc (insert i J') A last c hn hs
  rw [Finset.prod_insert hJ'i] at H
  have he : (∏ l∈J',colorMass w (A l))=(∏ l∈J',colorMass w (projection K l)) := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [A,(Finset.mem_erase.mp hl).1]
  rw [he] at H
  have H' : fiberMass w last c Kc ≤ colorMass w (projection Kc i) *
      (∏ l∈J',colorMass w (projection K l)) := by simpa [A] using H
  have hprod : (∏ l∈J',colorMass w (projection K l)) ≤ b^J'.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun l _ => colorMass_nonneg hw _) hJbound
  have hprod' := hprod.trans (pow_le_pow_of_le_one hb0 hb1 hJ'card)
  have hprod'' : (∏ l∈J',colorMass w (projection K l)) ≤ Real.exp (-9949/10000) := hprod'.trans hPower
  by_contra! hs'
  change colorMass w (projection Kc i)≤99/100 at hs'
  have HH := mul_le_mul hs' hprod''
    (Finset.prod_nonneg (fun l _ => colorMass_nonneg hw _)) (by norm_num)
  rw [fiber_proj_slice w K last c] at H'
  linarith [fs_projection_margin]

end LSZTightCycles.GeneralCycle
