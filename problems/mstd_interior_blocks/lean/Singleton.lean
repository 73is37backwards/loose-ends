module

public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section
open scoped Pointwise
namespace MSTDInterior
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def A (k : ℤ) : Finset ℤ :=
  {0,1,3,4} ∪ Finset.Icc 9 (k+9) ∪ {k+11,k+12,k+15,k+18,k+19,k+20,k+21}

def Left : Finset ℤ := {0,1,3,4}
def Right : Finset ℤ := {11,12,15,18,19,20,21}
theorem left_mem (k : ℤ) {a : ℤ} (ha : a∈Left) : a∈A k := by
  simp [Left] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> simp [A]
theorem right_mem (k : ℤ) {a : ℤ} (ha : a∈Right) : k+a∈A k := by
  simp [Right] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [A]
theorem left_sums : Finset.Icc 0 8 ⊆ Left+Left := by decide
theorem right_sums : Finset.Icc 31 42 ⊆ Right+Right := by decide
theorem right_diffs : Finset.Icc 14 21 ⊆ Right-Left := by decide

theorem mem_bounds {k x : ℤ} (hk : 0≤k) (hx : x∈A k) : 0≤x ∧ x≤k+21 := by
  simp [A] at hx
  omega

theorem mem_middle {k x : ℤ} (h1 : 9≤x) (h2 : x≤k+9) : x∈A k := by
  simp [A,h1,h2]

theorem sum_full {k : ℤ} (hk : 11≤k) :
    A k + A k = Finset.Icc 0 (2*k+42) := by
  ext n
  constructor
  · intro hn
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
    have h1 := mem_bounds (by omega : 0≤k) ha
    have h2 := mem_bounds (by omega : 0≤k) hb
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hn
    obtain ⟨hn0,hn1⟩ := Finset.mem_Icc.mp hn
    by_cases h : n≤8
    · obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_add.mp (left_sums (Finset.mem_Icc.mpr ⟨hn0,h⟩))
      exact Finset.mem_add.mpr ⟨a,left_mem k ha,b,left_mem k hb,he⟩
    · by_cases h2 : n≤k+9
      · exact Finset.mem_add.mpr ⟨0,by simp [A],n,mem_middle (by omega) h2,by omega⟩
      · by_cases h3 : n≤k+13
        · exact Finset.mem_add.mpr ⟨4,by simp [A],n-4,mem_middle (by omega) (by omega),by omega⟩
        · by_cases h4 : n≤k+18
          · exact Finset.mem_add.mpr ⟨9,mem_middle (by omega) (by omega),n-9,mem_middle (by omega) (by omega),by omega⟩
          · by_cases h5 : n≤2*k+18
            · exact Finset.mem_add.mpr ⟨k+9,mem_middle (by omega) (by omega),n-(k+9),mem_middle (by omega) (by omega),by omega⟩
            · by_cases h6 : n≤2*k+30
              · exact Finset.mem_add.mpr ⟨k+21,by simp [A],n-(k+21),mem_middle (by omega) (by omega),by omega⟩
              · have ht : n-2*k ∈ Finset.Icc (31:ℤ) 42 := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
                obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_add.mp (right_sums ht)
                exact Finset.mem_add.mpr ⟨k+a,right_mem k ha,k+b,right_mem k hb,by omega⟩

theorem missing_diff {k : ℤ} (hk : 11≤k) : k+13∉ A k - A k := by
  intro hn
  obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp hn
  simp [A] at ha hb
  omega

theorem neg_mem_diff {k n : ℤ} (hn : n∈A k - A k) : -n∈A k - A k := by
  obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp hn
  exact Finset.mem_sub.mpr ⟨b,hb,a,ha,by omega⟩

theorem nonneg_diff {k n : ℤ} (hk : 11≤k) (hn0 : 0≤n) (hn1 : n≤k+21)
    (hne : n≠k+13) : n∈A k - A k := by
  by_cases h1 : n≤k
  · exact Finset.mem_sub.mpr ⟨9+n,mem_middle (by omega) (by omega),9,mem_middle (by omega) (by omega),by omega⟩
  · by_cases h2 : n≤k+9
    · exact Finset.mem_sub.mpr ⟨n,mem_middle (by omega) h2,0,by simp [A],by omega⟩
    · by_cases h3 : n≤k+12
      · exact Finset.mem_sub.mpr ⟨k+21,by simp [A],k+21-n,mem_middle (by omega) (by omega),by omega⟩
      · have ht : n-k ∈ Finset.Icc (14:ℤ) 21 := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp (right_diffs ht)
        exact Finset.mem_sub.mpr ⟨k+a,right_mem k ha,b,left_mem k hb,by omega⟩

theorem diff_full {k : ℤ} (hk : 11≤k) :
    A k - A k = ((Finset.Icc (-k-21) (k+21)).erase (k+13)).erase (-k-13) := by
  ext n
  simp only [Finset.mem_erase,Finset.mem_Icc]
  constructor
  · intro hn
    have hp : n≠k+13 := fun he => missing_diff hk (he ▸ hn)
    have hm : n≠-k-13 := by
      intro he
      have hh := neg_mem_diff hn
      rw [he,show -(-k-13)=k+13 by ring] at hh
      exact missing_diff hk hh
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hn
    have h1 := mem_bounds (by omega : 0≤k) ha
    have h2 := mem_bounds (by omega : 0≤k) hb
    exact ⟨hm,hp,by omega,by omega⟩
  · rintro ⟨hm,hp,hn0,hn1⟩
    by_cases hh : 0≤n
    · exact nonneg_diff hk hh hn1 hp
    · have h := nonneg_diff hk (n:= -n) (by omega) (by omega) (by omega)
      simpa only [neg_neg] using neg_mem_diff h

theorem eventual_defect (k : ℤ) (hk : 11≤k) :
    (A k+A k).card = (A k-A k).card+2 := by
  rw [sum_full hk,diff_full hk,Finset.card_erase_of_mem,Finset.card_erase_of_mem]
  · simp only [Int.card_Icc]
    omega
  · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · simp only [Finset.mem_erase,Finset.mem_Icc]
    omega

theorem first_defect : (A 1+A 1).card=(A 1-A 1).card+1 := by decide
theorem second_defect : (A 2+A 2).card=(A 2-A 2).card+2 := by decide

end MSTDInterior
