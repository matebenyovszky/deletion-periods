import OddSumIdentity
import OddClassification
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}
lemma dyAnti : Antitone dy := by
  intro i j ij
  unfold dy
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ij)

lemma earlyCard (many : n-1 ≤ S.card) : (earlyRows n S).card = n-1 := by
  have ls : late n S ⊆ S := filter_subset _ _
  rw [earlyRows,card_sdiff_of_subset ls]
  have z := lateCard many
  omega

lemma sumFirst (T : Finset ℕ) :
    ∑ i ∈ T, dy i ≤ 2 - 2*dy T.card := by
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
  rw [← dyRange,← eq,sum_image (fun _ hx _ hy e => rankInj hx hy e)]
  apply sum_le_sum
  intro i _
  apply dyAnti
  unfold rank
  exact (card_le_card inter_subset_right).trans_eq (card_range i)

def familyUpper (n a : ℕ) : ℚ :=
  1 + (2 - 2*dy (n-1)) / n - (1 - (n:ℚ)⁻¹)*dy a

theorem upperFamily (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : reciprocal (family n a S) ≤ familyUpper n a := by
  rw [sumIdentity hn odd sub,familyUpper,div_eq_mul_inv]
  have h := sumFirst (earlyRows n S)
  rw [earlyCard many] at h
  have pos : 0 ≤ (n:ℚ)⁻¹ := by positivity
  have cap : (n:ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn.le)
  have tail : 0 ≤ ∑ i ∈ late n S, dy i := sum_nonneg (fun i _ => (dyPos i).le)
  linarith only [mul_le_mul_of_nonneg_left h pos,mul_nonneg (sub_nonneg.mpr cap) tail]

theorem upperAttained (hn : 1 < n) (odd : Odd n) (ha : n-1 ≤ a) :
    reciprocal (family n a (range (n-1))) = familyUpper n a := by
  have empty : late n (range (n-1)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨mem,ge⟩ := mem_filter.mp hi
    have le : rank (range (n-1)) i ≤ i := by
      unfold rank
      exact (card_le_card inter_subset_right).trans_eq (card_range i)
    exact (mem_range.mp mem).not_ge (ge.trans le)
  rw [sumIdentity hn odd (range_mono ha),earlyRows,empty,sdiff_empty,sum_empty,
    dyRange,familyUpper,div_eq_mul_inv]
  ring

theorem familyMaximum (hn : 1 < n) (odd : Odd n) (ha : n-1 ≤ a) :
    IsGreatest (reciprocal '' (↑(candidates n a) : Set (Finset ℕ))) (familyUpper n a) := by
  constructor
  · exact ⟨family n a (range (n-1)),mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_powerset.mpr (range_mono ha),by rw [card_range]⟩,rfl⟩,upperAttained hn odd ha⟩
  rintro _ ⟨D,hD,rfl⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hD
  obtain ⟨sub,many⟩ := mem_filter.mp ht
  exact upperFamily hn odd (mem_powerset.mp sub) many

#print axioms sumFirst
#print axioms upperFamily
#print axioms upperAttained
#print axioms familyMaximum
end Deletion.Extremal
