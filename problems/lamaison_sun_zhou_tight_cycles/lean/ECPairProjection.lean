module
public import problems.lamaison_sun_zhou_tight_cycles.lean.ECArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCExtreme
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def badRanks (w : C→ℝ) (K : Finset (Tuple k C)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => colorMass w (projection K i) ≤ 1/2)

theorem ec_bad_card {w : C→ℝ} (hw : weightOK w) (hk : 1000000≤k)
    (K : Finset (Tuple k C)) (hq : (73/200:ℝ)<(k:ℝ)*mass w K) :
    (badRanks w K).card≤ecR k := by
  by_contra! h
  have H := partial_prod_bound (Finset.univ : Finset (Fin k)) (badRanks w K)
    (fun i => colorMass w (projection K i)) (1/2)
    (Finset.subset_univ _) (fun i _ => colorMass_nonneg hw _)
    (fun i _ => colorMass_le_one hw _) (by norm_num)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have HM := (mass_le_projection_prod hw K).trans H
  have HP : (1/2:ℝ)^(badRanks w K).card ≤ (1/2:ℝ)^ecR k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
  have HF := (HM.trans HP).trans_lt (ec_bad_pow k hk)
  have hkpos : (0:ℝ)<k := by positivity
  have HR := (lt_div_iff₀ (by positivity : 0<3*(k:ℝ))).mp HF
  nlinarith

theorem ec_fiber_large
    {w : C→ℝ} (hw : weightOK w) (hk : 1000000≤k)
    (T K : Finset (Tuple k C)) (hKT : K⊆T)
    (first last : Fin k) (I : Finset (Fin k)) (L : ℕ)
    (hne : first≠last) (hfirst : first∉I) (hlast : last∉I)
    (hcard : I.card=L) (hL : 99*k≤100*L)
    (hAX : Disjoint (projection K last) (projection K first))
    (hsep : ∀ j∈I, Disjoint (projection K j) (projection K last))
    (hloss : ∀ i c, fiberMass w i c (T\K)≤ecEps k)
    (hp : (73/200:ℝ)<(k:ℝ)*(mass w T-ecEps k))
    (htUpper : (k:ℝ)*colorMass w (projection K last)<13/10)
    (hEuler : ∀ c ∈ projection K last, ∑ i, fiberMass w i c T = (k:ℝ)*mass w T) :
    ∀ c ∈ projection K last, (44/125:ℝ)<fiberMass w last c K := by
  classical
  let A := projection K last
  let a := colorMass w A
  let b := 1-a
  let J := insert first I
  let S := (Finset.univ : Finset (Fin k)).erase last
  let E := S \ J
  have ha0 : 0≤a := colorMass_nonneg hw _
  have ha1 : a≤1 := colorMass_le_one hw _
  have hb0 : 0≤b := by dsimp [b]; linarith
  have hb1 : b≤1 := by dsimp [b]; linarith
  have hJlast : last∉J := by simp [J,hlast,hne.symm]
  have hJS : J⊆S := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he; exact hJlast (he ▸ hi)
  have hJcard : J.card=L+1 := by simp [J,hfirst,hcard]
  have hScard : S.card=k-1 := by simp [S]
  have hEcard : E.card=k-2-L := by
    dsimp [E]
    rw [Finset.card_sdiff_of_subset hJS,hJcard,hScard]
    omega
  have hEbound : 100*E.card≤k := by
    have H := Finset.card_le_card hJS
    rw [hJcard,hScard] at H
    rw [hEcard]
    omega
  have hJsep : ∀ i∈J, Disjoint (projection K i) A := by
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hiI
    · simpa [he,A] using hAX.symm
    · exact hsep i hiI
  have hJbound : ∀ i∈J, colorMass w (projection K i)≤b := by
    intro i hi
    exact colorMass_le_one_sub_of_disjoint hw (hJsep i hi)
  intro c hc
  have hcA : c∈A := hc
  have hz : ∀ i∈J, fiberMass w i c K=0 := by
    intro i hi
    apply fiberMass_eq_zero_of_notMem_projection
    intro hi'
    exact (Finset.disjoint_left.mp (hJsep i hi) hi' hcA)
  have hE : ∀ i∈E, fiberMass w i c K≤a*b^(L+1) := by
    intro i hi
    let Q := insert last J
    have hiQ : i∉Q := by
      intro hiQ
      rcases Finset.mem_insert.mp hiQ with he|hj
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1).1 he
      · exact (Finset.mem_sdiff.mp hi).2 hj
    have H := fiberMass_le_restricted_prod hw K Q (projection K) i c hiQ
      (fun t ht j _ => projection_mem ht j)
    change fiberMass w i c K≤∏ j∈insert last J,colorMass w (projection K j) at H
    rw [Finset.prod_insert hJlast] at H
    change fiberMass w i c K ≤ a * (∏ j∈J, colorMass w (projection K j)) at H
    have hP : (∏ j∈J, colorMass w (projection K j))≤b^J.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => colorMass_nonneg hw _) hJbound
    rw [hJcard] at hP
    exact H.trans (mul_le_mul_of_nonneg_left hP ha0)
  have hL' : ∀ i : Fin k, fiberMass w i c T - fiberMass w i c K≤ecEps k := by
    intro i
    rw [← fiberMass_sdiff w i c hKT]
    exact hloss i c
  have hsumL := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hL' i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsumL
  have hsumE : ∑ i∈E, fiberMass w i c K≤(13/1000:ℝ) := by
    calc
      _ ≤ ∑ i∈E, a*b^(L+1) := Finset.sum_le_sum fun i hi => hE i hi
      _ = (E.card:ℝ)*(a*b^(L+1)) := by simp
      _ ≤ (E.card:ℝ)*a := by
        have H := pow_le_one₀ hb0 hb1 (n:=L+1)
        nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(E.card:ℝ)*a by positivity)]
      _ ≤ (13/1000:ℝ) := by
        have H : (100:ℝ)*(E.card:ℝ)≤k := by exact_mod_cast hEbound
        have H' := mul_le_mul_of_nonneg_right H ha0
        change (k:ℝ)*a<13/10 at htUpper
        nlinarith
  have hsumK : (∑ i, fiberMass w i c K) =
      fiberMass w last c K + ∑ i∈E, fiberMass w i c K := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => fiberMass w i c K) (Finset.mem_univ last)]
    congr 1
    symm
    apply Finset.sum_subset (fun i hi => (Finset.mem_sdiff.mp hi).1)
    intro i hi hnot
    apply hz i
    by_contra hn
    exact hnot (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  rw [hEuler c hc, hsumK] at hsumL
  linarith

omit [Fintype C] in
def pairProjection (S : Finset (Tuple k C)) (i j : Fin k) : Finset (C×C) :=
  S.image (fun t => (t i,t j))

omit [Fintype C] [DecidableEq C] in
def pairMass (w : C→ℝ) (P : Finset (C×C)) : ℝ :=
  ∑ x∈P,w x.1*w x.2

omit [DecidableEq C] in
theorem pairMass_nonneg {w : C→ℝ} (hw : weightOK w) (P : Finset (C×C)) :
    0≤pairMass w P := Finset.sum_nonneg (fun _ _ => mul_nonneg (hw.1 _) (hw.1 _))

omit [Fintype C] in
theorem pairProjection_mem {S : Finset (Tuple k C)} {t : Tuple k C} (ht : t∈S)
    (i j : Fin k) : (t i,t j)∈pairProjection S i j := Finset.mem_image_of_mem _ ht

theorem fiber_pair_bound
    {w : C→ℝ} (hw : weightOK w) (S : Finset (Tuple k C))
    (i j last : Fin k) (c : C) (hi : i≠last) (hj : j≠last) (hij : i≠j)
    (J : Finset (Fin k)) (hJi : i∉J) (hJj : j∉J) (hJl : last∉J)
    (A : Fin k→Finset C) (hA : ∀ t∈S,∀ l∈J,t l∈A l) :
    fiberMass w last c S ≤ pairMass w (pairProjection S i j) *
      (∏ l∈J,colorMass w (A l)) := by
  classical
  let P := pairProjection S i j
  let F : C×C → Finset (Tuple k C) := fun x => S.filter (fun t => t i=x.1 ∧ t j=x.2)
  have hSF : S⊆P.biUnion F := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨(t i,t j),pairProjection_mem ht i j,Finset.mem_filter.mpr ⟨ht,rfl,rfl⟩⟩
  have hF : ∀ x∈P, fiberMass w last c (F x) ≤
      w x.1*w x.2*(∏ l∈J,colorMass w (A l)) := by
    intro x _
    let B : Fin k → Finset C := fun l => if l=i then {x.1} else if l=j then {x.2} else A l
    let Q := insert i (insert j J)
    have hlj : last∉Q := by simp [Q,hi.symm,hj.symm,hJl]
    have hQ : ∀ t ∈ F x, ∀ l ∈ Q, t l ∈ B l := by
      intro t ht l hl
      obtain ⟨htS,hti,htj⟩ := Finset.mem_filter.mp ht
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp [B,hti]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp [B,hij.symm,htj]
      have hli : l≠i := fun e => hJi (e ▸ hl)
      have hlj : l≠j := fun e => hJj (e ▸ hl)
      simpa [B,hli,hlj] using hA t htS l hl
    have H := fiberMass_le_restricted_prod hw (F x) Q B last c hlj hQ
    have hQi : i∉insert j J := by simp [hij,hJi]
    change fiberMass w last c (F x)≤∏ l∈insert i (insert j J),colorMass w (B l) at H
    rw [Finset.prod_insert hQi,Finset.prod_insert hJj] at H
    have he : (∏ l∈J,colorMass w (B l))=(∏ l∈J,colorMass w (A l)) := by
      apply Finset.prod_congr rfl
      intro l hl
      have hli : l≠i := fun e => hJi (e ▸ hl)
      have hlj : l≠j := fun e => hJj (e ▸ hl)
      simp [B,hli,hlj]
    rw [he] at H
    simpa [B,colorMass,hij.symm,mul_assoc] using H
  calc
    _ ≤ fiberMass w last c (P.biUnion F) := fiberMass_mono hw hSF last c
    _ ≤ ∑ x∈P,fiberMass w last c (F x) := fiberMass_biUnion_le hw last c P F
    _ ≤ ∑ x∈P,w x.1*w x.2*(∏ l∈J,colorMass w (A l)) :=
      Finset.sum_le_sum hF
    _ = _ := by unfold pairMass; rw [Finset.sum_mul]

theorem ec_pair_projection_large
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (first last : Fin k) (I : Finset (Fin k)) (L : ℕ)
    (hne : first≠last) (hfirst : first∉I) (hlast : last∉I)
    (hcard : I.card=L)
    (hAX : Disjoint (projection K last) (projection K first))
    (hsep : ∀ j∈I, Disjoint (projection K j) (projection K last))
    (c : C) (hMass : (44/125:ℝ)<fiberMass w last c K)
    (hPower : (1-colorMass w (projection K last))^(L-1)<45/100)
    (i j : Fin k) (hi : i≠last) (hj : j≠last) (hij : i≠j) :
    (3/4:ℝ)<pairMass w (pairProjection (K.filter (fun t=>t last=c)) i j) := by
  classical
  let Kc := K.filter (fun t => t last=c)
  let J := insert first I
  let J' := (J.erase i).erase j
  let b := 1-colorMass w (projection K last)
  have hb0 : 0≤b := by dsimp [b]; linarith [colorMass_le_one hw (projection K last)]
  have hb1 : b≤1 := by dsimp [b]; linarith [colorMass_nonneg hw (projection K last)]
  have hJlast : last∉J := by simp [J,hlast,hne.symm]
  have hJ'J : J'⊆J := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hJi : i∉J' := by
    intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hJj : j∉J' := by simp [J']
  have hJl : last∉J' := fun h => hJlast (hJ'J h)
  have hJcard : J.card=L+1 := by simp [J,hfirst,hcard]
  have hJ'card : L-1≤J'.card := by
    have H1 := Finset.pred_card_le_card_erase (s := J) (a := i)
    have H2 := Finset.pred_card_le_card_erase (s := J.erase i) (a := j)
    change L-1≤((J.erase i).erase j).card
    rw [hJcard] at H1
    omega
  have hJbound : ∀ l∈J',colorMass w (projection K l)≤b := by
    intro l hl
    apply colorMass_le_one_sub_of_disjoint hw
    rcases Finset.mem_insert.mp (hJ'J hl) with rfl|hl
    · exact hAX.symm
    · exact hsep _ hl
  have H := fiber_pair_bound hw Kc i j last c hi hj hij J' hJi hJj hJl
    (projection K) (fun t ht l _ => projection_mem (Finset.mem_filter.mp ht).1 l)
  have hprod : (∏ l∈J',colorMass w (projection K l)) ≤ b^J'.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun l _ => colorMass_nonneg hw _) hJbound
  have hprod' := hprod.trans (pow_le_pow_of_le_one hb0 hb1 hJ'card)
  have hprod'' : (∏ l∈J',colorMass w (projection K l)) < 45/100 := hprod'.trans_lt hPower
  by_contra! hs
  change pairMass w (pairProjection Kc i j)≤3/4 at hs
  have HH := mul_le_mul hs hprod''.le
    (Finset.prod_nonneg (fun l _ => colorMass_nonneg hw _)) (by norm_num)
  rw [fiber_proj_slice w K last c] at H
  linarith

theorem ec_single_projection_large
    {w : C→ℝ} (hw : weightOK w) (K : Finset (Tuple k C))
    (first last : Fin k) (I : Finset (Fin k)) (L : ℕ)
    (hne : first≠last) (hfirst : first∉I) (hlast : last∉I)
    (hcard : I.card=L)
    (hAX : Disjoint (projection K last) (projection K first))
    (hsep : ∀ j∈I, Disjoint (projection K j) (projection K last))
    (c : C) (hMass : (44/125:ℝ)<fiberMass w last c K)
    (hPower : (1-colorMass w (projection K last))^(L-1)<45/100)
    (i : Fin k) (hi : i≠last) :
    (3/4:ℝ)<colorMass w (projection (K.filter (fun t=>t last=c)) i) := by
  classical
  let Kc := K.filter (fun t => t last=c)
  let J := insert first I
  let J' := J.erase i
  let b := 1-colorMass w (projection K last)
  let A := fun l : Fin k => if l=i then projection Kc i else projection K l
  have hb0 : 0≤b := by dsimp [b]; linarith [colorMass_le_one hw (projection K last)]
  have hb1 : b≤1 := by dsimp [b]; linarith [colorMass_nonneg hw (projection K last)]
  have hJlast : last∉J := by simp [J,hlast,hne.symm]
  have hJ'last : last∉J' := fun h => hJlast (Finset.mem_of_mem_erase h)
  have hJ'i : i∉J' := by simp [J']
  have hJcard : J.card=L+1 := by simp [J,hfirst,hcard]
  have hJ'card : L-1≤J'.card := by
    have H := Finset.pred_card_le_card_erase (s := J) (a := i)
    rw [hJcard] at H
    change L-1≤(J.erase i).card
    omega
  have hJbound : ∀ l∈J',colorMass w (projection K l)≤b := by
    intro l hl
    apply colorMass_le_one_sub_of_disjoint hw
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hl) with rfl|hl
    · exact hAX.symm
    · exact hsep _ hl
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
  have hprod'' : (∏ l∈J',colorMass w (projection K l)) < 45/100 := hprod'.trans_lt hPower
  by_contra! hs'
  change colorMass w (projection Kc i)≤3/4 at hs'
  have HH := mul_le_mul hs' hprod''.le
    (Finset.prod_nonneg (fun l _ => colorMass_nonneg hw _)) (by norm_num)
  rw [fiber_proj_slice w K last c] at H'
  linarith

end LSZTightCycles.ShortCycle
