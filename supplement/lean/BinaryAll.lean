import BinaryGrow
import BinaryEight
import BinaryNine
import BinarySixty
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem Carrier.iterate {D : Finset ℕ} {E W P : ℕ} (h : Carrier D E W P)
    (k : ℕ) (lo : D.card ≤ k) : ∃ U Q, Carrier U E W Q ∧ U.card = k := by
  induction k,lo using Nat.le_induction with
  | base => exact ⟨D,P,h,rfl⟩
  | succ k _ ih =>
    obtain ⟨V,Q,c,sz⟩ := ih
    obtain ⟨U,hu,su⟩ := c.step
    exact ⟨U,_,hu,by omega⟩

/-- Only one seed is needed. Grow the 72-row without ever touching 18. -/
theorem ends (k : ℕ) (lo : 8 ≤ k) : EvenFive k 5 ∧ EvenFive k k := by
  have shape : Shape SplitEight.D 9 := by
    refine ⟨SplitEight.irreducible,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide +kernel⟩
  have start : Carrier SplitEight.D 9 1 8 := by
    exact ⟨shape,by decide,by decide,by decide,by decide +kernel,
      by decide +kernel,by decide +kernel⟩
  obtain ⟨U,Q,h,sz⟩ := start.iterate k (by rw [show SplitEight.D.card = 8 by decide +kernel]; exact lo)
  have both := h.toShape.both (by decide)
  rwa [sz] at both

/-- All seven advertised pairs have concrete witnesses. This is the
existence direction only at size eight. -/
theorem eightWitnesses :
    Occurs 8 5 5 ∧ Occurs 8 5 8 ∧ Occurs 8 6 6 ∧ Occurs 8 6 7 ∧
    Occurs 8 7 7 ∧ Occurs 8 7 8 ∧ Occurs 8 9 9 :=
  ⟨Seed8_5.pair8_5_5,Seed8_5.pair8_5_8,Seed8_6.pair8_6_6,
   Seed8_6.pair8_6_7,Seed8_7.pair8_7_7,Seed8_7.pair8_7_8,fullDiagonal 8 (by decide)⟩

theorem nineDiagonal (r : ℕ) (lo : 5 ≤ r) (hi : r ≤ 10) : Occurs 9 r r := by
  have dis : r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases dis with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Seed9_5.pair9_5_5
  · exact Seed9_6.pair9_6_6
  · exact Seed9_7.pair9_7_7
  · exact Seed9_8.pair9_8_8
  · exact Seed9_9.pair9_9_9
  · exact fullDiagonal 9 (by decide)

/-- Theorem 18(3). A direct induction on k only requires the diagonal
at nine and the five-row subcover for each larger size. -/
theorem partThree (k : ℕ) (hk : 9 ≤ k) :
    ∀ r : ℕ, 5 ≤ r → r ≤ k+1 → Occurs k r r := by
  induction k,hk using Nat.le_induction with
  | base => exact nineDiagonal
  | succ k h ih =>
    intro r lo hi
    by_cases eq : r = 5
    · subst r
      exact (ends (k+1) (by omega)).1.occurs
    · have h' := (ih (r-1) (by omega) (by omega)).step
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h'

#print axioms Carrier.iterate
#print axioms ends
#print axioms eightWitnesses
#print axioms nineDiagonal
#print axioms partThree
end Deletion.BinarySizes
