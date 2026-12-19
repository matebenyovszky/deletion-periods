import AuditPieces
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

theorem slice120_4 : piece 120 cuts120 (Digit.divisors 120 \ pivot120) {30} := by
  decide +kernel
#print axioms slice120_4
end Deletion.AuditData
