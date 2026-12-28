module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeTargets
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- All excluded target pairs lie in two bad-coordinate strips or a diagonal band.
The set may contain pairs outside the actual rank square, which only helps the
covering implication and is included in the conservative cardinal bound. -/
theorem fs_large_targets_twice {b k : ℕ} (hs : fsSlab b k) (G : Finset ℕ)
    (hG : (Finset.Icc 1 k \ G).card≤2*2^(12*b)) :
    ∃ B : Finset (ℕ×ℕ),10^26*B.card≤k*k ∧
      ∀ j u,1≤j → j≤k → 1≤u → u≤k → (j,u)∉B →
        2*fsW b<j ∧ j+2*fsW b<k ∧ 2*fsW b<u ∧ u+2*fsW b<k ∧
        (j+4*fsW b<u ∨ u+4*fsW b<j) ∧
        (∀ x,1≤x → x≤k → x≤j+fsW b → j≤x+fsW b → x∈G) ∧
        (∀ x,1≤x → x≤k → x≤u+fsW b → u≤x+fsW b → x∈G) := by
  classical
  let W := fsW b
  let R := Finset.Icc 1 k
  let I := R \ G
  let D := I.biUnion (fun x => Finset.Icc (x-W) (x+W))
  let C := (Finset.Icc 1 (2*W) ∪ Finset.Icc (k-2*W) k) ∪ D
  let E := R.biUnion (fun j => {j} ×ˢ Finset.Icc (j-4*W) (j+4*W))
  let B := ((C ×ˢ R) ∪ (R ×ˢ C)) ∪ E
  have hR : R.card=k := by simp [R,Nat.card_Icc]
  have hI : I.card≤2*2^(12*b) := hG
  have hD : D.card≤(2*W+1)*(2*2^(12*b)) := by
    calc
      _ ≤ ∑ x∈I,(Finset.Icc (x-W) (x+W)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x∈I,(2*W+1) := by
        apply Finset.sum_le_sum
        intro x _
        rw [Nat.card_Icc]
        omega
      _ = I.card*(2*W+1) := by simp
      _ ≤ _ := by rw [Nat.mul_comm]; gcongr
  have hC : C.card≤4*W+2+(2*W+1)*(2*2^(12*b)) := by
    have H₁ := Finset.card_union_le (Finset.Icc 1 (2*W) ∪ Finset.Icc (k-2*W) k) D
    have H₂ := Finset.card_union_le (Finset.Icc 1 (2*W)) (Finset.Icc (k-2*W) k)
    rw [Nat.card_Icc,Nat.card_Icc] at H₂
    change C.card≤_ at H₁
    omega
  have hE : E.card≤k*(8*W+1) := by
    calc
      _ ≤ ∑ j∈R,({j} ×ˢ Finset.Icc (j-4*W) (j+4*W)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j∈R,(8*W+1) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.card_product,Finset.card_singleton,one_mul,Nat.card_Icc]
        omega
      _ = _ := by simp [hR]
  have hB : B.card≤2*k*(4*W+2+(2*W+1)*(2*2^(12*b)))+k*(8*W+1) := by
    have H₁ := Finset.card_union_le ((C ×ˢ R) ∪ (R ×ˢ C)) E
    have H₂ := Finset.card_union_le (C ×ˢ R) (R ×ˢ C)
    rw [Finset.card_product,Finset.card_product,hR] at H₂
    change B.card≤_ at H₁
    have H₃ := Nat.mul_le_mul_left k hC
    nlinarith
  refine ⟨B,?_,?_⟩
  · apply fs_large_exception_bound hs
    have HW : 0<W := by dsimp [W]; unfold fsW; positivity
    nlinarith [Nat.zero_le (k*W*2^(12*b))]
  intro j u hj0 hj1 hu0 hu1 hnot
  have hjR : j∈R := Finset.mem_Icc.mpr ⟨hj0,hj1⟩
  have huR : u∈R := Finset.mem_Icc.mpr ⟨hu0,hu1⟩
  have hjC : j∉C := by
    intro h
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_product.mpr ⟨h,huR⟩)))))
  have huC : u∉C := by
    intro h
    exact hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_product.mpr ⟨hjR,h⟩)))))
  have hbound : ∀ x,1≤x → x≤k → x∉C → 2*W<x ∧ x+2*W<k := by
    intro x hx0 hx1 hx
    constructor
    · by_contra! h
      exact hx (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_Icc.mpr ⟨hx0,h⟩)))))
    · by_contra! h
      exact hx (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_Icc.mpr ⟨by omega,hx1⟩)))))
  have hnear : ∀ x, x∉C → ∀ y,1≤y → y≤k → y≤x+W → x≤y+W → y∈G := by
    intro x hx y hy0 hy1 hy2 hy3
    by_contra h
    have hyI : y∈I := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hy0,hy1⟩,h⟩
    have hxD : x∈D := Finset.mem_biUnion.mpr ⟨y,hyI,Finset.mem_Icc.mpr ⟨by omega,hy3⟩⟩
    exact hx (Finset.mem_union.mpr (Or.inr hxD))
  have hsep : j+4*W<u ∨ u+4*W<j := by
    by_contra! h
    have huI : u∈Finset.Icc (j-4*W) (j+4*W) := Finset.mem_Icc.mpr ⟨by omega,h.1⟩
    have hjuE : (j,u)∈E := Finset.mem_biUnion.mpr ⟨j,hjR,Finset.mem_product.mpr
      ⟨by simp,huI⟩⟩
    exact hnot (Finset.mem_union.mpr (Or.inr hjuE))
  exact ⟨(hbound j hj0 hj1 hjC).1,(hbound j hj0 hj1 hjC).2,
    (hbound u hu0 hu1 huC).1,(hbound u hu0 hu1 huC).2,hsep,hnear j hjC,hnear u huC⟩


/-- For arbitrary S,G passed to FullTapeFamily.cover, eligible neighborhoods
must avoid S as well as lie in G. The larger union of bad coordinates is
still well within the dyadic exception budget. -/
theorem fs_large_targets_avoid {b k : ℕ} (hs : fsSlab b k) (S G : Finset ℕ)
    (hS : S.card≤2^b) (hG : (Finset.Icc 1 k \ G).card≤2^(12*b)) :
    ∃ B : Finset (ℕ×ℕ),10^26*B.card≤k*k ∧
      ∀ j u,1≤j → j≤k → 1≤u → u≤k → (j,u)∉B →
        2*fsW b<j ∧ j+2*fsW b<k ∧ 2*fsW b<u ∧ u+2*fsW b<k ∧
        (j+4*fsW b<u ∨ u+4*fsW b<j) ∧
        (∀ x,1≤x → x≤k → x≤j+fsW b → j≤x+fsW b → x∈G ∧ x∉S) ∧
        (∀ x,1≤x → x≤k → x≤u+fsW b → u≤x+fsW b → x∈G ∧ x∉S) := by
  classical
  have Hsub : (Finset.Icc 1 k \ (G\S))⊆((Finset.Icc 1 k\G)∪S) := by
    intro x hx
    obtain ⟨hxR,hxGS⟩ := Finset.mem_sdiff.mp hx
    by_cases h : x∈G
    · exact Finset.mem_union.mpr (Or.inr (by by_contra hn; exact hxGS (Finset.mem_sdiff.mpr ⟨h,hn⟩)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxR,h⟩))
  have HB : (Finset.Icc 1 k\(G\S)).card≤2*2^(12*b) := by
    have H := (Finset.card_le_card Hsub).trans (Finset.card_union_le _ _)
    have Hpow : (2:ℕ)^b≤2^(12*b) := fs_nat_pow_le _ _ (by omega)
    omega
  obtain ⟨B,hB,hGood⟩ := fs_large_targets_twice hs (G\S) HB
  refine ⟨B,hB,?_⟩
  intro j u hj0 hj1 hu0 hu1 hnot
  obtain ⟨hjlo,hjhi,hulo,huhi,hsep,hjG,huG⟩ := hGood j u hj0 hj1 hu0 hu1 hnot
  exact ⟨hjlo,hjhi,hulo,huhi,hsep,fun x h1 h2 h3 h4 => Finset.mem_sdiff.mp (hjG x h1 h2 h3 h4),
    fun x h1 h2 h3 h4 => Finset.mem_sdiff.mp (huG x h1 h2 h3 h4)⟩

end LSZTightCycles.GeneralCycle
