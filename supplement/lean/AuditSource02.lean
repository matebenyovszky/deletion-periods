import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src02 : Projects {2,3,4,8,9,18,32,48,72,96} 3 2 3 := by
  have h := verified [2, 3, 4, 8, 9, 18, 32, 48, 72, 96] 288 3 2 3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 18, 32, 48, 72, 96] : List ℕ).toFinset = ({2,3,4,8,9,18,32,48,72,96} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src02
end Deletion.AuditData
