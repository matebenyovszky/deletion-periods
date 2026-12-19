import BinarySlice

namespace Deletion.BinarySizes
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- All eligible moduli if the only multiples of three are the three
old rows, and neither of the new rows was already present. -/
def eligible (N e : ℕ) := (divisors N).filter
    (fun m => (¬ 3 ∣ m ∨ m = 3 ∨ m = 6 ∨ m = 12) ∧ m ≠ 4 ∧ m ≠ 2*e)

theorem countLimit : ∀ i : Fin 86, 0 < i.val → F (12*i.val) ≤ 10 →
    ∀ e ∈ divisors (12*i.val), 2 < e → 2 ∣ e → ¬ 4 ∣ e → ¬ 3 ∣ e →
      (eligible (12*i.val) e).card ≤ F (12*i.val) := by
  decide +kernel

#print axioms countLimit
end Deletion.BinarySizes
