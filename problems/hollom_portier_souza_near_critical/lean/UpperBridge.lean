module
public import problems.hollom_portier_souza_near_critical.lean.Upper
public import problems.hollom_portier_souza_near_critical.lean.SignMass
public import problems.hollom_portier_souza_near_critical.lean.FiniteCounting
public import problems.hollom_portier_souza_near_critical.lean.RectangleCollision
@[expose] public section

namespace RLOUpper
open Finset
open scoped BigOperators Classical
noncomputable section

def upperX (k L:ℕ) : Fin (k+(k+1)+L)→ℝ :=
  blockCoordinate k (k+1) L (Real.sqrt (1-1/(k:ℝ))) (Real.sqrt (1-1/(k:ℝ))) 0

def upperY (k L:ℕ) : Fin (k+(k+1)+L)→ℝ :=
  blockCoordinate k (k+1) L (1/Real.sqrt (k:ℝ)) (-1/Real.sqrt (k:ℝ)) 1

theorem upper_unit (k L:ℕ) (hk:1≤k) :
    ∀ i, (upperX k L i)^2+(upperY k L i)^2=1 := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have ha : 0≤1-1/(k:ℝ) := sub_nonneg.mpr ((div_le_iff₀ kp).2 (by linarith))
  have hs : (Real.sqrt (1-1/(k:ℝ)))^2+(1/Real.sqrt (k:ℝ))^2=1 := by
    rw [Real.sq_sqrt ha,div_pow,Real.sq_sqrt kp.le]
    ring
  intro i
  refine Fin.addCases (fun u=>?_) (fun l=>?_) i
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) u
    · simpa [upperX,upperY,blockCoordinate] using hs
    · simpa [upperX,upperY,blockCoordinate,neg_div] using hs
  · simp [upperX,upperY,blockCoordinate]

theorem upper_coordinates (k L:ℕ) (s:Fin (k+(k+1)+L)→Bool) :
    let a := splitBlockSigns k (k+1) L s
    RLOCollision.signedSum (upperX k L) s = hor k (trueCount a.1) (trueCount a.2.1) ∧
    RLOCollision.signedSum (upperY k L) s = vert k L (trueCount a.1) (trueCount a.2.1) (trueCount a.2.2) := by
  dsimp only
  constructor
  · change (∑ i, signReal (s i) * upperX k L i) = _
    unfold upperX
    rw [blockCoordinate_eq]
    unfold hor signed
    ring
  · change (∑ i, signReal (s i) * upperY k L i) = _
    unfold upperY
    rw [blockCoordinate_eq]
    unfold vert signed
    ring

theorem upperMass_prob (k L:ℕ) (δ:ℝ) :
    RLOCount.prob (fun s:Fin (k+(k+1)+L)→Bool =>
      (RLOCollision.signedSum (upperX k L) s)^2+
      (RLOCollision.signedSum (upperY k L) s)^2≤(1+δ)^2) =
      upperMass k L δ := by
  classical
  have he : (fun s:Fin (k+(k+1)+L)→Bool =>
      (RLOCollision.signedSum (upperX k L) s)^2+
      (RLOCollision.signedSum (upperY k L) s)^2≤(1+δ)^2) =
    (fun s:Fin (k+(k+1)+L)→Bool =>
      good k L δ (trueCount (splitBlockSigns k (k+1) L s).1)
        (trueCount (splitBlockSigns k (k+1) L s).2.1)
        (trueCount (splitBlockSigns k (k+1) L s).2.2)) := by
    funext s
    rw [(upper_coordinates k L s).1,(upper_coordinates k L s).2]
    rfl
  rw [he,RLOCount.prob,RLOCount.cnt_eq_card,RLOCount.size]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact flatBlockFrequency_mass k (k+1) L (good k L δ)

theorem upper_actual (k L:ℕ) (δ:ℝ)
    (hk:4≤k) (hL:k≤L) (he:Even L) (hd:0≤δ) (hd':δ≤1/4) :
    ∃ x y:Fin (k+(k+1)+L)→ℝ, (∀ i,x i^2+y i^2=1) ∧
      RLOCount.prob (fun s:Fin (k+(k+1)+L)→Bool =>
        (RLOCollision.signedSum x s)^2+(RLOCollision.signedSum y s)^2≤(1+δ)^2)
      ≤864*(radius k δ+1/Real.sqrt (k:ℝ))/(k:ℝ) := by
  refine ⟨upperX k L,upperY k L,upper_unit k L (by omega),?_⟩
  rw [upperMass_prob]
  exact upperMass_le hk hL he hd hd'

theorem upper_actual_odd (n:ℕ) (δ:ℝ)
    (hn:17≤n) (hod:Odd n) (hd:0<δ) (hd':δ≤1/4) (hsize:5≤(n:ℝ)*δ) :
    ∃ x y:Fin n→ℝ, (∀ i,x i^2+y i^2=1) ∧
      RLOCount.prob (fun s:Fin n→Bool =>
        (RLOCollision.signedSum x s)^2+(RLOCollision.signedSum y s)^2≤(1+δ)^2)
      ≤13000*Real.sqrt δ/(n:ℝ) := by
  let k := n/4
  let L := n-2*k-1
  obtain ⟨j,hj⟩ := hod
  have hk : 4≤k := by omega
  have hL : k≤L := by omega
  have he : Even L := ⟨L/2,by omega⟩
  have hN : n=k+(k+1)+L := by omega
  have hNk : n≤5*k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc : (n:ℝ)≤5*(k:ℝ) := by exact_mod_cast hNk
  have hkδ : 1≤(k:ℝ)*δ := by
    nlinarith [mul_le_mul_of_nonneg_right hc hd.le]
  have hinv : 1/(k:ℝ)≤δ := (div_le_iff₀ kp).2 (by linarith)
  have hr : radius k δ≤2*Real.sqrt δ := by
    unfold radius
    calc
      _≤Real.sqrt (4*δ) := Real.sqrt_le_sqrt (by nlinarith)
      _=2*Real.sqrt δ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)];norm_num
  have hb : 1/Real.sqrt (k:ℝ)≤Real.sqrt δ := by
    rw [← Real.sqrt_one,←Real.sqrt_div (by norm_num : (0:ℝ)≤1)]
    exact Real.sqrt_le_sqrt hinv
  have hbound : 864*(radius k δ+1/Real.sqrt (k:ℝ))/(k:ℝ)≤
      13000*Real.sqrt δ/(n:ℝ) := by
    calc
      _≤864*(2*Real.sqrt δ+Real.sqrt δ)/(k:ℝ) := by
        apply (div_le_div_iff_of_pos_right kp).2
        linarith
      _=2592*Real.sqrt δ/(k:ℝ) := by ring
      _≤12960*Real.sqrt δ/(n:ℝ) := by
        apply (div_le_div_iff₀ kp np).2
        have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg δ)
        nlinarith
      _≤_ := by
        apply (div_le_div_iff_of_pos_right np).2
        linarith [Real.sqrt_nonneg δ]
  -- Transport finite indexed arrays along the exact length equality.
  have h := upper_actual k L δ hk hL he hd.le hd'
  obtain ⟨x,y,hunit,hupper⟩ := h
  have he' : k+(k+1)+L=n := hN.symm
  let e : Fin n ≃ Fin (k+(k+1)+L) := finCongr hN
  let X : Fin n→ℝ := x ∘ e
  let Y : Fin n→ℝ := y ∘ e
  refine ⟨X,Y,fun i=>hunit (e i),?_⟩
  let E : (Fin n→Bool) ≃ (Fin (k+(k+1)+L)→Bool) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  have hsum (w:Fin (k+(k+1)+L)→ℝ) (s:Fin n→Bool) :
      RLOCollision.signedSum (w∘e) s=RLOCollision.signedSum w (E s) := by
    unfold RLOCollision.signedSum
    exact e.sum_comp (fun i=>RLOCollision.bitSign (E s i)*w i)
  have hprob : RLOCount.prob (fun s:Fin n→Bool =>
      (RLOCollision.signedSum X s)^2+(RLOCollision.signedSum Y s)^2≤(1+δ)^2) =
    RLOCount.prob (fun s:Fin (k+(k+1)+L)→Bool =>
      (RLOCollision.signedSum x s)^2+(RLOCollision.signedSum y s)^2≤(1+δ)^2) := by
    simp only [X,Y,hsum]
    unfold RLOCount.prob
    rw [RLOCount.cnt_equiv E (fun s:Fin (k+(k+1)+L)→Bool =>
      (RLOCollision.signedSum x s)^2+(RLOCollision.signedSum y s)^2≤(1+δ)^2)]
    have hs : RLOCount.size (Fin n→Bool)=RLOCount.size (Fin (k+(k+1)+L)→Bool) := by
      unfold RLOCount.size
      exact_mod_cast Fintype.card_congr E
    rw [hs]
  rw [hprob]
  exact hupper.trans hbound

end
#print axioms upper_actual
#print axioms upper_actual_odd
end RLOUpper
