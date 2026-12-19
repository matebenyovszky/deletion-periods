import OddSumUpper
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}

/-- Of a fixed number of distinct levels before a, the final consecutive
levels have the smallest total weight. -/
theorem sumLast (T : Finset ℕ) (a : ℕ) (sub : T ⊆ range a) :
    2*((2:ℚ)^T.card - 1)*dy a ≤ ∑ i ∈ T, dy i := by
  induction a generalizing T with
  | zero =>
    have e : T = ∅ := by simpa using sub
    simp [e]
  | succ a ih =>
    rw [dyStep]
    by_cases h : a ∈ T
    · have inc : T.erase a ⊆ range a := by
        intro i hi
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        exact mem_range.mpr (by have := mem_range.mp (sub mem); omega)
      have e := ih _ inc
      have count : (T.erase a).card+1 = T.card := card_erase_add_one h
      rw [← sum_erase_add T dy h,← count,pow_succ]
      linarith
    have inc : T ⊆ range a := by
      intro i hi
      have ne : i ≠ a := fun e => h (e ▸ hi)
      exact mem_range.mpr (by have := mem_range.mp (sub hi); omega)
    have pos := sum_nonneg (s:=T) (fun i _ => (dyPos i).le)
    linarith only [ih T inc,pos]

theorem lateBound (hn : 1 < n) (sub : S ⊆ range a) (many : n-1 ≤ S.card) :
    (2*((2:ℚ)^(n-1)-1))*dy a +
      ((n:ℚ)-1) * (∑ i ∈ late n S, dy i) ≤ ∑ i ∈ earlyRows n S, dy i := by
  have ne : (earlyRows n S).Nonempty := card_pos.mp (by rw [earlyCard many]; omega)
  let t := (earlyRows n S).max' ne
  have tm : t ∈ earlyRows n S := max'_mem _ ne
  have high : t+1 ≤ a := mem_range.mp (sub (mem_sdiff.mp tm).1)
  have incl : earlyRows n S ⊆ range (t+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ i hi))
  have before := sumLast _ _ incl
  rw [earlyCard many] at before
  have inc : late n S ⊆ range a \ range (t+1) := by
    intro i hi
    obtain ⟨mem,ge⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨sub mem,?_⟩
    intro bad
    have le : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp bad)
    exact (mem_sdiff.mp tm).2 (mem_filter.mpr ⟨(mem_sdiff.mp tm).1,ge.trans (rankMono S le)⟩)
  have after : ∑ i ∈ late n S, dy i ≤ ∑ i ∈ range a \ range (t+1), dy i :=
    sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => (dyPos i).le)
  rw [sum_sdiff_eq_sub (range_mono high),dyRange,dyRange] at after
  have two : ∀ b : ℕ, (b:ℚ) + 1 ≤ (2:ℚ)^b := by
    intro b
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℚ) b]
  have coeff := two (n-1)
  rw [Nat.cast_sub hn.le,Nat.cast_one] at coeff
  have non : 0 ≤ (n:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hn.le)
  have prod := mul_nonneg (sub_nonneg.mpr coeff) (sub_nonneg.mpr (dyAnti high))
  linarith only [before,mul_le_mul_of_nonneg_left after non,prod]

#print axioms sumLast
#print axioms lateBound
end Deletion.Extremal
