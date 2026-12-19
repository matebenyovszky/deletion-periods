import OddSumLower
import ExtremalCount
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem TwoShapes.sharpReciprocals {n a : ℕ} (hn : 1 < n) (odd : Odd n) (ha : n-1 ≤ a) :
    let V := reciprocal '' {D : Finset ℕ | TwoShapes.Allowed D n ∧ Good D ∧ MIN D ∧ D.lcm id = n*2^a}
    IsLeast V (familyLower n a) ∧ IsGreatest V (familyUpper n a) := by
  have eq : {D : Finset ℕ | TwoShapes.Allowed D n ∧ Good D ∧ MIN D ∧ D.lcm id = n*2^a} =
      (↑(candidates n a) : Set (Finset ℕ)) := by
    ext D
    exact (TwoShapes.exactFamilies hn odd).symm
  dsimp only
  rw [eq]
  exact ⟨familyMinimum hn odd ha,familyMaximum hn odd ha⟩

/-- Among all irreducible k-sets attaining the largest possible modulus,
both bounds on the sum of reciprocals are attained. -/
theorem maximalReciprocalRange (k : ℕ) (hk : 5 ≤ k) :
    let V := reciprocal '' {D : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet D ∧
      D.card = k ∧ 3*2^(k-3) ∈ D ∧ ∀ m ∈ D, m ≤ 3*2^(k-3)}
    IsLeast V (1 + (4/3:ℚ)*dy (k-3)) ∧ IsGreatest V (3/2 - (2/3:ℚ)*dy (k-3)) := by
  have eq : {D : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet D ∧
      D.card = k ∧ 3*2^(k-3) ∈ D ∧ ∀ m ∈ D, m ≤ 3*2^(k-3)} =
      (↑(candidates 3 (k-3)) : Set (Finset ℕ)) := by
    ext D
    change _ ↔ D ∈ candidates 3 (k-3)
    rw [classification Nat.prime_three (by decide : Odd 3)]
    constructor
    · rintro ⟨irr,sz,mem,_⟩
      exact ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,mem⟩
    · rintro ⟨irr,sz,mem⟩
      have g := (Erdos1189.irreducible_iff D).mpr irr
      exact ⟨g,by omega,mem,upperAll k hk g (by omega)⟩
  have lo : familyLower 3 (k-3) = 1 + (4/3:ℚ)*dy (k-3) := by norm_num [familyLower]
  have hi : familyUpper 3 (k-3) = 3/2 - (2/3:ℚ)*dy (k-3) := by norm_num [familyUpper,dy]
  dsimp only
  rw [eq,← lo,← hi]
  exact ⟨familyMinimum (by decide) (by decide) (by omega),familyMaximum (by decide) (by decide) (by omega)⟩

#print axioms TwoShapes.sharpReciprocals
#print axioms maximalReciprocalRange
end Deletion.Extremal
