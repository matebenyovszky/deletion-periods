import RhoExtension
namespace Deletion.Rho
set_option autoImplicit false
set_option maxHeartbeats 900000000
set_option maxRecDepth 65536
theorem step120 : step 120 := by decide +kernel
#print axioms step120
end Deletion.Rho

