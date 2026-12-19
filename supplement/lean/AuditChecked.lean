import AuditGraph
namespace Deletion.AuditData
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536
theorem checked : checkTable keep table = true := by decide +kernel
#print axioms checked
end Deletion.AuditData
