import OddSumUniqueLower
import OddSumEndpoints
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem maximalReciprocalEquality (k : ℕ) (hk : 5 ≤ k) (D : Finset ℕ)
    (irr : Erdos1189.IsIrreducibleCoveringSet D) (sz : D.card = k)
    (mem : 3*2^(k-3) ∈ D) :
    (reciprocal D = 1 + (4/3:ℚ)*dy (k-3) ↔ D = family 3 (k-3) (finalLevels 3 (k-3))) ∧
    (reciprocal D = 3/2 - (2/3:ℚ)*dy (k-3) ↔ D = family 3 (k-3) (range 2)) := by
  have cand : D ∈ candidates 3 (k-3) := by
    rw [classification Nat.prime_three (by decide : Odd 3)]
    exact ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,mem⟩
  have lo : familyLower 3 (k-3) = 1 + (4/3:ℚ)*dy (k-3) := by norm_num [familyLower]
  have hi : familyUpper 3 (k-3) = 3/2 - (2/3:ℚ)*dy (k-3) := by norm_num [familyUpper,dy]
  rw [← lo,← hi]
  constructor
  · constructor
    · intro h
      obtain ⟨T,ht,rfl⟩ := mem_image.mp cand
      obtain ⟨sub,many⟩ := mem_filter.mp ht
      rw [(uniqueLower (n:=3) (by decide) (by decide) (mem_powerset.mp sub) many).mp h]
    · rintro rfl
      exact lowerAttained (by decide) (by decide) (by omega)
  · constructor
    · intro h
      obtain ⟨T,ht,rfl⟩ := mem_image.mp cand
      obtain ⟨sub,many⟩ := mem_filter.mp ht
      rw [(uniqueUpper (n:=3) (by decide) (by decide) (mem_powerset.mp sub) many).mp h]
    · rintro rfl
      exact upperAttained (by decide) (by decide) (by omega)

#print axioms maximalReciprocalEquality
end Deletion.Extremal
