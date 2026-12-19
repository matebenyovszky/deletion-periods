import ScalarCore
namespace Deletion.Digit.Scalar
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

def lane (E : Finset ℕ) (a : ℕ → ℤ) (x : ℤ) (k : ℕ) :=
  chip (x%(k:ℤ)) (a k%(k:ℤ)) (weight E k 9) +
  chip (x%(k:ℤ)) (a (k*3)%(k:ℤ)) (weight E (k*3) 3) +
  chip (x%(k:ℤ)) (a (k*9)%(k:ℤ)) (weight E (k*9) 1)

theorem lightTop (E : Finset ℕ) (a : ℕ → ℤ) (v : ℤ) :
    ∃ x : ℤ, x%8 = v%8 ∧ lane E a x 16 ≤ top E := by
  have ne : v%16 ≠ (v+8)%16 := by omega
  have bound := cheapPair ne (a 16%16) (a 48%16) (a 144%16) 0
    (weight E 16 9) (weight E 48 3) (weight E 144 1) 0
  have zero (u : ℤ) : chip u 0 0 = 0 := by simp [chip]
  simp only [zero,add_zero] at bound
  change min (lane E a v 16) (lane E a (v+8) 16) ≤ top E at bound
  rcases min_le_iff.mp bound with h|h
  · exact ⟨v,rfl,h⟩
  · exact ⟨v+8,by omega,h⟩

private theorem chipShrink (E : Finset ℕ) (u v : ℤ) (m w : ℕ) :
    chip u v (weight E m w) ≤ chip u v w := by
  unfold chip weight
  split_ifs <;> omega

/-- The three rows at level 16 can leave a positive lower envelope on
only one parent modulo 8, bounded there by the clipped total. -/
theorem singleParent (E : Finset ℕ) (a : ℕ → ℤ) :
    ∃ t : ℤ, ∀ v : ℤ, ∃ x : ℤ, x%8 = v%8 ∧ lane E a x 16 ≤ chip (v%8) (t%8) (top E) := by
  obtain ⟨t,t0,t8,pick⟩ := Tree.top a
  refine ⟨t,fun v => ?_⟩
  rw [Int.emod_eq_of_lt t0 t8]
  by_cases e : v%8 = t
  · unfold chip
    rw [if_pos e]
    exact lightTop E a v
  obtain ⟨x,hx,h⟩ := pick v
  have zero (w : ℕ) : chip (v%8) t w = 0 := if_neg e
  rw [zero] at h ⊢
  refine ⟨x,hx,le_trans ?_ h⟩
  exact Nat.add_le_add (Nat.add_le_add
    (chipShrink E (x%16) (a 16%16) 16 9) (chipShrink E (x%16) (a 48%16) 48 3))
    (chipShrink E (x%16) (a 144%16) 144 1)

#print axioms lightTop
#print axioms singleParent
end Deletion.Digit.Scalar
