import OddSumUpper
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}
lemma sumFirstEq {T : Finset ℕ}
    (h : ∑ i ∈ T, dy i = 2 - 2*dy T.card) : T = range T.card := by
  have eq : T.image (rank T) = range T.card := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      simpa only [mem_range] using (show rank T j < T.card from by
        apply card_lt_card
        refine ⟨inter_subset_left,?_⟩
        intro sub
        exact (lt_irrefl j) (mem_range.mp (mem_inter.mp (sub hj)).2))
    rw [card_range,card_image_of_injOn (fun _ hx _ hy e => rankInj hx hy e)]
  rw [← dyRange,← eq,sum_image (fun _ hx _ hy e => rankInj hx hy e)] at h
  have le (i : ℕ) : rank T i ≤ i := by
    unfold rank
    exact (card_le_card inter_subset_right).trans_eq (card_range i)
  apply eq_of_subset_of_card_le
  · intro j hj
    have b : rank T j ∈ T.image (rank T) := mem_image.mpr ⟨j,hj,rfl⟩
    rw [eq,mem_range] at b
    rw [mem_range]
    by_contra ge
    have lt : rank T j < j := lt_of_lt_of_le b (not_lt.mp ge)
    have strict : dy j < dy (rank T j) := by
      calc
        dy j ≤ dy (rank T j + 1) := dyAnti lt
        _ < dy (rank T j) := by rw [dyStep]; linarith [dyPos (rank T j)]
    have bad := Finset.sum_lt_sum (s:=T) (f:=dy) (g:=fun j => dy (rank T j))
      (fun i _ => dyAnti (le i)) ⟨j,hj,strict⟩
    exact bad.ne h
  · rw [card_range]

theorem uniqueUpper (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    reciprocal (family n a S) = familyUpper n a ↔ S = range (n-1) := by
  constructor
  · intro h
    rw [sumIdentity hn odd sub,familyUpper,div_eq_mul_inv] at h
    have bound := sumFirst (earlyRows n S)
    rw [earlyCard many] at bound
    have pos : 0 < (n:ℚ)⁻¹ := by positivity
    have cap : (n:ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
    have empty : late n S = ∅ := by
      by_contra ne
      have st : 0 < ∑ i ∈ late n S, dy i :=
        Finset.sum_pos (fun i _ => dyPos i) (nonempty_iff_ne_empty.mpr ne)
      linarith only [h, mul_le_mul_of_nonneg_left bound pos.le,mul_pos (sub_pos.mpr cap) st]
    have e : earlyRows n S = S := by rw [earlyRows,empty,sdiff_empty]
    have c := earlyCard many
    rw [e] at c
    rw [e,empty,sum_empty] at h
    have sm : ∑ i ∈ S, dy i = 2 - 2*dy S.card := by
      rw [c]
      apply mul_left_cancel₀ pos.ne'
      linarith only [h]
    exact (sumFirstEq sm).trans (congrArg range c)
  · rintro rfl
    have le := card_le_card sub
    rw [card_range,card_range] at le
    exact upperAttained hn odd le

#print axioms sumFirstEq
#print axioms uniqueUpper
end Deletion.Extremal
