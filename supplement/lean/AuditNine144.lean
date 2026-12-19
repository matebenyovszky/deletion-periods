import AuditTrial
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def cuts144 : List ℕ := [1,72,48,2,36,16,4,18,8,6,12,9]
theorem nine144 : ∀ D ∈ powersetCard 9 (divisors 144),
    critical 144 cuts144 D → tested 144 D := by decide +kernel
#print axioms nine144
end Deletion.AuditData
