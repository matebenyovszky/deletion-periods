import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 65536
theorem done108 : AtPeriod 108 :=
  runTrial 108 [1,36,4,12,2] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done108
end Deletion.AuditData
