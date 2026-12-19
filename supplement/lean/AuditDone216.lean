import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 950000000
set_option maxRecDepth 65536
theorem done216 : AtPeriod 216 :=
  runTrial 216 [1,72,24,8,108,2,4,12,6,54] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done216
end Deletion.AuditData
