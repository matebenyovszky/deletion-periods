import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src06 : Projects {2,3,4,9,16,18,24,32,36,48,96} 3 2 3 := by
  have h := verified [2, 3, 4, 9, 16, 18, 24, 32, 36, 48, 96] 288 3 2 3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 9, 16, 18, 24, 32, 36, 48, 96] : List ℕ).toFinset = ({2,3,4,9,16,18,24,32,36,48,96} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src06
end Deletion.AuditData
