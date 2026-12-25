module

public import problems.radnaasumberel_weighted_hull_areas.lean.LabelBase

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

/-- The first, second, and third consecutive label clusters have the balanced integer sizes. -/
def balancedCluster (n:ℕ) (i:Fin n) : Fin 3 :=
  if i.val < n/3 then 0 else if i.val < n/3+(n+1)/3 then 1 else 2

lemma card_between (n a b:ℕ) (hab:a ≤ b) (hbn:b ≤ n) :
    ((Finset.univ:Finset (Fin n)).filter (fun i=>a ≤ i.val ∧ i.val < b)).card=b-a := by
  classical
  let S:= (Finset.univ:Finset (Fin n)).filter (fun i=>a ≤ i.val ∧ i.val < b)
  change S.card=b-a
  rw [← Fintype.card_fin (n:=b-a),← Finset.card_univ]
  let e (i:Fin n) (hi:i∈S) : Fin (b-a) := ⟨i.val-a,by
    have H := (Finset.mem_filter.mp hi).2; omega⟩
  refine Finset.card_bij e (fun _ _=>Finset.mem_univ _) ?_ ?_
  · intro i hi j hj h
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have he := congrArg Fin.val h
    change i.val-a=j.val-a at he
    exact Fin.ext (by omega)
  · intro j _
    let i:Fin n := ⟨a+j.val,by have H:=j.isLt; omega⟩
    have hi:i∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change a ≤ a+j.val ∧ a+j.val < b; have H:=j.isLt; omega⟩
    exact ⟨i,hi,Fin.ext (by change a+j.val-a=j.val; omega)⟩

lemma cluster_zero_iff (n:ℕ) (i:Fin n) : balancedCluster n i=0 ↔ i.val < n/3 := by
  unfold balancedCluster; split_ifs  <;> simp_all
lemma cluster_one_iff (n:ℕ) (i:Fin n) : balancedCluster n i=1 ↔ n/3 ≤ i.val ∧ i.val < n/3+(n+1)/3 := by
  unfold balancedCluster; split_ifs <;> simp_all
lemma cluster_two_iff (n:ℕ) (i:Fin n) : balancedCluster n i=2 ↔ n/3+(n+1)/3 ≤ i.val := by
  unfold balancedCluster; split_ifs <;> simp_all
  omega

lemma cluster_card_zero (n:ℕ) : ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=0)).card=n/3 := by
  have he : (Finset.univ.filter (fun i=>balancedCluster n i=0))=
      (Finset.univ.filter (fun i:Fin n=>0 ≤ i.val ∧ i.val < n/3)) := by ext i; simp [cluster_zero_iff]
  rw [he,card_between n 0 (n/3) (by omega) (by omega),Nat.sub_zero]
lemma cluster_card_one (n:ℕ) : ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=1)).card=(n+1)/3 := by
  have he : (Finset.univ.filter (fun i=>balancedCluster n i=1))=
      (Finset.univ.filter (fun i:Fin n=>n/3 ≤ i.val ∧ i.val < n/3+(n+1)/3)) := by ext i; simp [cluster_one_iff]
  rw [he,card_between n (n/3) (n/3+(n+1)/3) (by omega) (by omega)]
  omega
lemma cluster_card_two (n:ℕ) : ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=2)).card=(n+2)/3 := by
  have he : (Finset.univ.filter (fun i=>balancedCluster n i=2))=
      (Finset.univ.filter (fun i:Fin n=>n/3+(n+1)/3 ≤ i.val ∧ i.val < n)) := by ext i; simp [cluster_two_iff]
  rw [he,card_between n (n/3+(n+1)/3) n (by omega) (by omega)]
  omega

lemma balancedCluster_surjective (n:ℕ) (hn:3 ≤ n) : Function.Surjective (balancedCluster n) := by
  intro r; fin_cases r
  · have H : 0 < ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=0)).card := by rw [cluster_card_zero]; omega
    obtain ⟨i,hi⟩:=Finset.card_pos.mp H; exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · have H : 0 < ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=1)).card := by rw [cluster_card_one]; omega
    obtain ⟨i,hi⟩:=Finset.card_pos.mp H; exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  · have H : 0 < ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=2)).card := by rw [cluster_card_two]; omega
    obtain ⟨i,hi⟩:=Finset.card_pos.mp H; exact ⟨i,(Finset.mem_filter.mp hi).2⟩

lemma cluster_multiplicity (n:ℕ) (f:Fin 3→P) (hf:Function.Injective f) (j:Fin 3) :
    multiplicity (f ∘ balancedCluster n) (f j)=
      ((Finset.univ:Finset (Fin n)).filter (fun i=>balancedCluster n i=j)).card := by
  classical
  unfold multiplicity
  congr 1
  ext i
  simp [Function.comp_apply,hf.eq_iff]

lemma cluster_support (n:ℕ) (hn:3 ≤ n) (f:Fin 3→P) :
    support (f ∘ balancedCluster n)={f 0,f 1,f 2} := by
  classical
  ext z; rw [mem_support]
  constructor
  · rintro ⟨i,hi⟩
    have hh : ∀ r:Fin 3, r=0 ∨ r=1 ∨ r=2 := by
      intro r; fin_cases r <;> simp
    have h := hh (balancedCluster n i)
    rcases h with h|h|h  <;> simp [Function.comp_apply,h] at hi  <;> simp [← hi]
  · intro hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · obtain ⟨i,hi⟩:=balancedCluster_surjective n hn 0
      exact ⟨i,by simp [Function.comp_apply,hi]⟩
    · obtain ⟨i,hi⟩:=balancedCluster_surjective n hn 1
      exact ⟨i,by simp [Function.comp_apply,hi]⟩
    · obtain ⟨i,hi⟩:=balancedCluster_surjective n hn 2
      exact ⟨i,by simp [Function.comp_apply,hi]⟩

/-- Balanced multiplicities on a triangle attain the exact bound among labelled configurations. -/
theorem balanced_cluster_attains (n:ℕ) (hn:3 ≤ n) (f:Fin 3→P) (hf:Function.Injective f) :
    totalArea (f ∘ balancedCluster n)=(balanced n:ℝ)*labelHull (f ∘ balancedCluster n) := by
  have h01 : f 0≠f 1 := fun h=>by have :=hf h; contradiction
  have h02 : f 0≠f 2 := fun h=>by have :=hf h; contradiction
  have h12 : f 1≠f 2 := fun h=>by have :=hf h; contradiction
  rw [total_three _ h01 h02 h12 (cluster_support n hn f)]
  rw [cluster_multiplicity n f hf 0,cluster_multiplicity n f hf 1,cluster_multiplicity n f hf 2,
    cluster_card_zero,cluster_card_one,cluster_card_two]
  simp [balanced,Nat.cast_mul]

#print axioms balancedCluster_surjective
#print axioms balanced_cluster_attains
end Radnaasumberel
