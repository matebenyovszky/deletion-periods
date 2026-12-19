import AuditPieces
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

theorem slice288_7 : piece 288 cuts288 (Digit.divisors 288 \ pivot288) {9,16,24} := by
  decide +kernel
#print axioms slice288_7
end Deletion.AuditData
