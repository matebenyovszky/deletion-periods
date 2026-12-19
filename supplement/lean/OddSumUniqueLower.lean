import OddSumUniqueUpper
import OddSumLower
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}
theorem tailStrict (hn : 2 < n) (sub : S ⊆ range a) (many : n-1 ≤ S.card)
    (tail : late n S ≠ ∅) :
    (2*((2:ℚ)^(n-1)-1))*dy a +
      ((n:ℚ)-1) * (∑ i ∈ late n S, dy i) < ∑ i ∈ earlyRows n S, dy i := by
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
  have two : ∀ b : ℕ, 2 ≤ b → (b:ℚ) + 1 < (2:ℚ)^b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℚ) b]
  have one : 1 ≤ n := by omega
  have coeff := two (n-1) (by omega)
  rw [Nat.cast_sub one,Nat.cast_one] at coeff
  have non : 0 ≤ (n:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast one)
  have st : 0 < ∑ i ∈ late n S, dy i :=
    Finset.sum_pos (fun i _ => dyPos i) (nonempty_iff_ne_empty.mpr tail)
  have dif : 0 < dy (t+1) - dy a := by linarith only [after,st]
  have prod := mul_pos (sub_pos.mpr coeff) dif
  linarith only [before,mul_le_mul_of_nonneg_left after non,prod]

theorem uniqueLower (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    reciprocal (family n a S) = familyLower n a ↔ S = finalLevels n a := by
  have ha := many.trans (card_le_card sub)
  rw [card_range] at ha
  constructor
  · intro h
    have empty : late n S = ∅ := by
      by_contra ne
      have three : 2 < n := by obtain ⟨b,hb⟩ := odd; omega
      rw [sumIdentity hn odd sub,familyLower,div_eq_mul_inv] at h
      have np : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
      have e := mul_lt_mul_of_pos_left (tailStrict three sub many ne) (inv_pos.mpr np)
      have eq : (2:ℚ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn.le]
      rw [eq] at h
      have u := congrArg (fun x : ℚ => x * ∑ i ∈ late n S, dy i) (inv_mul_cancel₀ np.ne')
      linarith only [e,u,h]
    have ef : late n (finalLevels n a) = ∅ := by
      have e := lateCard (n:=n) (S:=finalLevels n a) (finalSize ha).ge
      rw [finalSize ha] at e
      exact card_eq_zero.mp (by omega)
    have c := earlyCard many
    rw [earlyRows,empty,sdiff_empty] at c
    have sf : finalLevels n a ⊆ range a := sdiff_subset
    have h' := h.trans (lowerAttained hn odd ha).symm
    rw [sumIdentity hn odd sub,sumIdentity hn odd sf,earlyRows,earlyRows,empty,ef,
      sdiff_empty,sdiff_empty,sum_empty] at h'
    have sm : ∑ i ∈ S, dy i = ∑ i ∈ finalLevels n a, dy i := by
      apply mul_left_cancel₀ (show (n:ℚ)⁻¹ ≠ 0 by positivity)
      linarith only [h']
    have ce : (range a \ S).card = a-(n-1) := by
      rw [card_sdiff_of_subset sub,card_range,c]
    have complement : range a \ S = range (a-(n-1)) := by
      rw [← ce]
      apply sumFirstEq
      rw [ce,sum_sdiff_eq_sub sub,sm,finalLevels,sum_sdiff_eq_sub (range_mono (Nat.sub_le _ _)),
        dyRange,dyRange]
      ring
    rw [finalLevels,← complement]
    ext i
    simp only [mem_sdiff]
    exact ⟨fun hi => ⟨sub hi,fun e => e.2 hi⟩,fun e => Classical.byContradiction fun h0 => e.2 ⟨e.1,h0⟩⟩
  · rintro rfl
    exact lowerAttained hn odd ha

#print axioms tailStrict
#print axioms uniqueLower
end Deletion.Extremal
