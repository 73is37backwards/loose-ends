module
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FourierFactors
@[expose] public section
open Finset ErdosHall
open scoped BigOperators
namespace Occupancy
noncomputable section

abbrev TiltBits (P:Finset ℕ) := ∀i:P,Fin (i.val+1)
def tiltChosen {P:Finset ℕ} (ω:TiltBits P) (i:P) : Prop := (ω i).val<2
instance tiltChosenDecidable {P:Finset ℕ} (ω:TiltBits P) (i:P) : Decidable (tiltChosen ω i) :=
  inferInstanceAs (Decidable ((ω i).val<2))
def tiltSelected {P:Finset ℕ} (ω:TiltBits P) : Finset P := univ.filter (tiltChosen ω)
def tiltYes (p:ℕ) : Finset (Fin (p+1)) := univ.filter (fun x=>x.val<2)
def tiltNo (p:ℕ) : Finset (Fin (p+1)) := univ \ tiltYes p

theorem tiltYes_card {p:ℕ} (hp:1≤p) : (tiltYes p).card=2 := by
  let a:Fin (p+1):=⟨0,by omega⟩
  let b:Fin (p+1):=⟨1,by omega⟩
  have he:tiltYes p={a,b}:=by
    ext x
    simp only [tiltYes,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hx
      rcases (show x.val=0∨x.val=1 from by omega) with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    · rintro (rfl|rfl) <;> simp [a,b]
  rw [he,card_insert_of_notMem,card_singleton]
  simp [a,b,Fin.ext_iff]

theorem tiltYes_mass {p:ℕ} (hp:1≤p) : eventProb (tiltYes p)=2/((p:ℝ)+1) := by
  rw [eventProb,tiltYes_card hp,Fintype.card_fin]
  push_cast
  norm_num

theorem tiltNo_mass {p:ℕ} (hp:1≤p) : eventProb (tiltNo p)=1-2/((p:ℝ)+1) := by
  rw [tiltNo,eventProb_compl,tiltYes_mass hp]

theorem tilt_selection_mean {p:ℕ} (hp:1≤p) (a:ℝ) :
    expect (fun x:Fin (p+1)=>if x.val<2 then a else 1)=1+2/((p:ℝ)+1)*(a-1) := by
  have he : (fun x:Fin (p+1)=>if x.val<2 then a else 1)=
      fun x=>1+(a-1)*ind (tiltYes p) x := by
    funext x
    by_cases h : x.val<2
    · have h' : x.val≤1:=by omega
      simp [h,h',ind,tiltYes]
    · have h' : ¬x.val≤1:=by omega
      simp [h,h',ind,tiltYes]
  rw [he,ErdosHall.expect_add,ErdosHall.expect_const,ErdosHall.expect_mul,ErdosHall.expect_ind,tiltYes_mass hp]
  ring

theorem expect_tilt_chosen_product (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val) (f:P→ℝ) :
    expect (fun ω:TiltBits P=>∏i,if tiltChosen ω i then f i else 1)=
      ∏ i:P,(1+2/((i.val:ℝ)+1)*(f i-1)) := by
  change expect (fun ω:∀i:P,Fin (i.val+1)=>∏i,if (ω i).val<2 then f i else 1)=_
  rw [expect_product (fun i:P=>Fin (i.val+1)) (fun i x=>if x.val<2 then f i else 1)]
  exact prod_congr rfl fun i _=>tilt_selection_mean (hp i) (f i)

theorem tilt_selected_probability (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val) (A:Finset P) :
    eventProb (univ.filter (fun ω:TiltBits P=>tiltSelected ω=A)) =
      ∏ i:P, if i∈A then 2/((i.val:ℝ)+1) else 1-2/((i.val:ℝ)+1) := by
  classical
  have he:(univ.filter (fun ω:TiltBits P=>tiltSelected ω=A))=
    box (fun i:P=>Fin (i.val+1)) (fun i=>if i∈A then tiltYes i.val else tiltNo i.val):=by
    ext ω
    simp only [mem_filter,mem_univ,true_and,box]
    constructor
    · intro he i
      have hh:i∈tiltSelected ω ↔ i∈A:=by rw [he]
      simp only [tiltSelected,mem_filter,mem_univ,true_and,tiltChosen] at hh
      by_cases hi:i∈A
      · simp only [hi,ite_true,tiltYes,mem_filter,mem_univ,true_and]
        exact hh.mpr hi
      · have hz:¬(ω i).val<2:=fun hz=>hi (hh.mp hz)
        simp only [hi,ite_false,tiltNo,mem_sdiff,mem_univ,true_and,tiltYes,mem_filter]
        exact hz
    · intro hh
      ext i
      specialize hh i
      by_cases hi:i∈A
      · simpa [hi,tiltSelected,tiltChosen,tiltYes] using hh
      · simpa [hi,tiltSelected,tiltChosen,tiltNo,tiltYes] using hh
  rw [he,box_probability]
  exact prod_congr rfl fun i _=>by by_cases hi:i∈A <;> simp [hi,tiltYes_mass (hp i),tiltNo_mass (hp i)]

theorem tilt_cylinder_independent (P:Finset ℕ) (S:Finset P) (E F:Finset (TiltBits P))
    (hE:∀x y,(∀i∈S,x i=y i)→(x∈E ↔ y∈E))
    (hF:∀x y,(∀i∉S,x i=y i)→(x∈F ↔ y∈F)) :
    eventProb (E∩F)=eventProb E*eventProb F :=
  cylinder_independent (fun i:P=>Fin (i.val+1)) S E F hE hF

theorem tilt_productLaw (P:Finset ℕ) (hp:∀ i:P, 1 ≤ i.val) :
    ProductLaw (fun (ω:TiltBits P) i=>decide (tiltChosen ω i)) (fun i=>2/((i.val:ℝ)+1)) := by
  intro f
  simpa only [decide_eq_true_eq] using expect_tilt_chosen_product P hp f

#print axioms tilt_productLaw
#print axioms expect_tilt_chosen_product
#print axioms tilt_selected_probability
#print axioms tilt_cylinder_independent
end
end Occupancy

