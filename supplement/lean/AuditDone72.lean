import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 65536
theorem done72 : AtPeriod 72 :=
  runTrial 72 [1,24,36,2,8,4,18] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done72
end Deletion.AuditData
