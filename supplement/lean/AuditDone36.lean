import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 65536
theorem done36 : AtPeriod 36 :=
  runTrial 36 [1,12] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done36
end Deletion.AuditData
