import OddSumIdentity
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000

def bitSum (T : Finset ℕ) : ℕ := ∑ i ∈ T, (2:ℕ)^i

/-- All subsets of the y available binary positions give all values below 2^y. -/
theorem bitImage (y : ℕ) : (range y).powerset.image bitSum = range (2^y) := by
  have surj : ∀ b : ℕ, b < 2^y → ∃ T ⊆ range y, bitSum T = b := by
    induction y with
    | zero =>
      intro b hb
      rw [pow_zero] at hb
      exact ⟨∅,empty_subset _,by simp [bitSum,show b = 0 by omega]⟩
    | succ y ih =>
      intro b hb
      rw [pow_succ] at hb
      by_cases h : b < 2^y
      · obtain ⟨T,sub,eq⟩ := ih b h
        exact ⟨T,sub.trans (range_mono (Nat.le_succ y)),eq⟩
      obtain ⟨T,sub,eq⟩ := ih (b-2^y) (by omega)
      have ne : y ∉ T := fun hy => (lt_irrefl y) (mem_range.mp (sub hy))
      refine ⟨insert y T,insert_subset (mem_range.mpr (Nat.lt_succ_self _))
        (sub.trans (range_mono (Nat.le_succ y))),?_⟩
      unfold bitSum at *
      rw [sum_insert ne,eq]
      omega
  symm
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨T,sub,eq⟩ := surj b (mem_range.mp hb)
    exact mem_image.mpr ⟨T,mem_powerset.mpr sub,eq⟩
  · rw [card_range]
    exact card_image_le.trans_eq (by rw [card_powerset,card_range])

theorem bitInj (y : ℕ) : Set.InjOn bitSum (↑(range y).powerset : Set (Finset ℕ)) := by
  apply injOn_of_card_image_eq
  rw [bitImage,card_range,card_powerset,card_range]

theorem evenDeduction (y d : ℕ) (h : d < 2^y) :
    ∃! T : Finset ℕ, T ⊆ range y ∧ 2 * bitSum T = 2 * d := by
  have mem : d ∈ (range y).powerset.image bitSum := by rw [bitImage]; exact mem_range.mpr h
  obtain ⟨T,ht,eq⟩ := mem_image.mp mem
  refine ⟨T,⟨mem_powerset.mp ht,by rw [eq]⟩,?_⟩
  rintro S ⟨hs,e⟩
  exact bitInj y (mem_powerset.mpr hs) ht (by omega)

#print axioms bitImage
#print axioms bitInj
#print axioms evenDeduction
end Deletion.Extremal
