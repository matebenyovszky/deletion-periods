import AuditSmall
import PeriodBound
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
def periods : Finset ℕ := {36,60,72,90,108,120,144,216,288}

theorem screen : ∀ i : Fin 513, 0 < i.val → F i.val + 1 ≤ 10 →
    F i.val + 1 ≤ (divisors i.val).card →
    i.val ∈ periods ∨ i.val ∣ 384 ∨ i.val ∣ 160 := by decide +kernel

theorem raw : (∑ n ∈ periods, ∑ k ∈ range 11,
    if F n + 1 ≤ k then (divisors n).card.choose k else 0) =
    28840 := by decide +kernel
#print axioms screen
#print axioms raw
end Deletion.AuditData
