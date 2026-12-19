import OddSumTail
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}
def familyLower (n a : ℕ) : ℚ := 1 + (((2:ℚ)^n-1)/n-1)*dy a

theorem lowerFamily (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : familyLower n a ≤ reciprocal (family n a S) := by
  rw [sumIdentity hn odd sub,familyLower,div_eq_mul_inv]
  have np : 0 < (n:ℚ) := by exact_mod_cast (show 0 < n by omega)
  have e := mul_le_mul_of_nonneg_left (lateBound hn sub many) (inv_nonneg.mpr np.le)
  have eq : (2:ℚ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn.le]
  rw [eq]
  have u := congrArg (fun x : ℚ => x * ∑ i ∈ late n S, dy i) (inv_mul_cancel₀ np.ne')
  linarith only [e,u]

def finalLevels (n a : ℕ) := range a \ range (a-(n-1))

lemma finalSize (ha : n-1 ≤ a) : (finalLevels n a).card = n-1 := by
  rw [finalLevels,card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range]
  omega

theorem lowerAttained (hn : 1 < n) (odd : Odd n) (ha : n-1 ≤ a) :
    reciprocal (family n a (finalLevels n a)) = familyLower n a := by
  have empty : late n (finalLevels n a) = ∅ := by
    have e := lateCard (n:=n) (S:=finalLevels n a) (finalSize ha).ge
    rw [finalSize ha] at e
    exact card_eq_zero.mp (by omega)
  have pow : dy (a-(n-1)) = (2:ℚ)^(n-1)*dy a := by
    have p : (2:ℚ)^a = 2^(n-1)*2^(a-(n-1)) := by
      rw [← pow_add,Nat.add_sub_of_le ha]
    unfold dy
    rw [p,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have eq : (2:ℚ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn.le]
  have sub : finalLevels n a ⊆ range a := sdiff_subset
  rw [sumIdentity hn odd sub,earlyRows,empty,sdiff_empty,sum_empty,finalLevels,
    sum_sdiff_eq_sub (range_mono (Nat.sub_le _ _)),dyRange,dyRange,pow,
    familyLower,div_eq_mul_inv,eq]
  ring

theorem familyMinimum (hn : 1 < n) (odd : Odd n) (ha : n-1 ≤ a) :
    IsLeast (reciprocal '' (↑(candidates n a) : Set (Finset ℕ))) (familyLower n a) := by
  constructor
  · have sub : finalLevels n a ⊆ range a := sdiff_subset
    exact ⟨family n a (finalLevels n a),mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_powerset.mpr sub,(finalSize ha).ge⟩,rfl⟩,lowerAttained hn odd ha⟩
  rintro _ ⟨D,hD,rfl⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hD
  obtain ⟨sub,many⟩ := mem_filter.mp ht
  exact lowerFamily hn odd (mem_powerset.mp sub) many

#print axioms lowerFamily
#print axioms lowerAttained
#print axioms familyMinimum
end Deletion.Extremal
