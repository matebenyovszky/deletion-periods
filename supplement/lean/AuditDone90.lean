import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 65536
theorem done90 : AtPeriod 90 :=
  runTrial 90 [1] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done90
end Deletion.AuditData
