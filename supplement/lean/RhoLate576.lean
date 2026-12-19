import RhoLate
namespace Deletion.Rho
set_option autoImplicit false
set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
theorem late576 : Late 576 [288,144] := by decide +kernel
#print axioms late576
end Deletion.Rho

