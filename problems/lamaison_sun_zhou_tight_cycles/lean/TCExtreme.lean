module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCSep
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem projection_mono {S T : Finset (Tuple k C)} (h : S ⊆ T) (i : Fin k) :
    projection S i ⊆ projection T i := by
  intro c hc
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨t,h ht,he⟩

omit [Fintype C] in
theorem fiber_proj_slice (w : C → ℝ) (K : Finset (Tuple k C))
    (i : Fin k) (c : C) :
    fiberMass w i c (K.filter fun t => t i=c) = fiberMass w i c K := by
  unfold fiberMass
  congr 1
  ext t
  simp

/-- Each final-color fiber has projection of mass > 1/2 in *every* other coordinate.
    This is the Euler argument that removes the exceptional coordinates. -/
theorem core_fiber_projection
    {w : C → ℝ} (hw : weightOK w) (hk : 601≤k)
    (T K : Finset (Tuple k C)) (hKT : K⊆T)
    (first last : Fin k) (I : Finset (Fin k))
    (hne : first≠last) (hfirst : first∉I) (hlast : last∉I)
    (hcard : I.card=tcL k)
    (hAX : Disjoint (projection K last) (projection K first))
    (hsep : ∀ j∈I, Disjoint (projection K j) (projection K last))
    (hloss : ∀ i c, fiberMass w i c (T\K)≤tcEps k)
    (hp : (73/200:ℝ)<(k:ℝ)*(mass w T-tcEps k))
    (ht : (3/5:ℝ)≤(k:ℝ)*colorMass w (projection K last))
    (hEuler : ∀ c ∈ projection K last, ∑ i, fiberMass w i c T = (k:ℝ)*mass w T) :
    ∀ c ∈ projection K last, ∀ j : Fin k, j≠last →
      (1/2:ℝ)<colorMass w (projection (K.filter fun t => t last=c) j) := by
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
  have hJcard : J.card=tcL k+1 := by simp [J,hfirst,hcard]
  have hScard : S.card=k-1 := by simp [S]
  have hEcard : E.card=tcS k := by
    dsimp [E]
    rw [Finset.card_sdiff_of_subset hJS,hJcard,hScard]
    simp [tcS]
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
  have hE : ∀ i∈E, fiberMass w i c K≤a*b^(tcL k+1) := by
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
  have hL : ∀ i : Fin k, fiberMass w i c T - fiberMass w i c K≤tcEps k := by
    intro i
    rw [← fiberMass_sdiff w i c hKT]
    exact hloss i c
  have hsumL := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hL i
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsumL
  have hsumE : ∑ i∈E, fiberMass w i c K≤(tcS k:ℝ)*(a*b^(tcL k+1)) := by
    calc
      _ ≤ ∑ i∈E, a*b^(tcL k+1) := Finset.sum_le_sum fun i hi => hE i hi
      _ = _ := by simp [hEcard]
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
  have hbnd := tc_euler_margin k hk a ha0 ha1 ht
  change b^tcL k/2 + (tcS k:ℝ)*a*b^(tcL k+1) < 73/200 at hbnd
  have hlastMass : b^tcL k/2 < fiberMass w last c K := by
    linarith [hsumE]
  intro j hj
  let Kc := K.filter fun t => t last=c
  let f : Fin k→ℝ := fun i => colorMass w (projection Kc i)
  by_contra! hsmall
  change f j ≤ 1/2 at hsmall
  let D : Finset (Fin k) := {j}
  let J' := J.erase j
  have hD : D⊆S := by
    intro i hi
    have he : i=j := Finset.mem_singleton.mp hi
    subst i
    exact Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have hJ' : J'⊆S\D := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hJS (Finset.mem_of_mem_erase hi), by simpa [D] using (Finset.mem_erase.mp hi).1⟩
  have hf0 : ∀ i∈S, 0≤f i := fun i _ => colorMass_nonneg hw _
  have hf1 : ∀ i∈S, f i≤1 := fun i _ => colorMass_le_one hw _
  have hB : ∀ i∈J', f i≤b := by
    intro i hi
    have H := colorMass_mono hw (projection_mono (Finset.filter_subset _ _) i : projection Kc i⊆projection K i)
    exact H.trans (hJbound i (Finset.mem_of_mem_erase hi))
  have H := prod_fixed_bound S D J' f b hD hJ' hf0 hf1 hb0 hB
  have hDprod : ∏ i∈D, f i = f j := by simp [D]
  rw [hDprod] at H
  have hcard' : tcL k≤J'.card := by
    have HH := Finset.pred_card_le_card_erase (s := J) (a := j)
    show tcL k≤(J.erase j).card
    rw [hJcard] at HH
    omega
  have hprod : ∏ i∈S, f i≤b^tcL k/2 := by
    calc
      _ ≤ f j*b^J'.card := H
      _ ≤ (1/2:ℝ)*b^J'.card := by gcongr
      _ ≤ (1/2:ℝ)*b^tcL k := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb0 hb1 hcard') (by norm_num)
      _ = _ := by ring
  have hs : last∉S := by simp [S]
  have HF := fiberMass_le_restricted_prod hw Kc S (projection Kc) last c hs
    (fun t ht i _ => projection_mem ht i)
  change fiberMass w last c Kc≤∏ i∈S, f i at HF
  have hEq : fiberMass w last c Kc=fiberMass w last c K := fiber_proj_slice w K last c
  rw [hEq] at HF
  exact (not_le_of_gt hlastMass) (HF.trans hprod)

end LSZTightCycles.ShortCycle
