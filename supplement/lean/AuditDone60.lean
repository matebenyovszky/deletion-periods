import AuditTrial
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 260000000
set_option maxRecDepth 65536
theorem done60 : AtPeriod 60 :=
  runTrial 60 [1,12] (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
#print axioms done60
end Deletion.AuditData
