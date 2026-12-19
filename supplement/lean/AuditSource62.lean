import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src62 : Projects {2,4,9,12,16,18,24,32,36,48,96} 3 2 3 := by
  have h := verified [2, 4, 9, 12, 16, 18, 24, 32, 36, 48, 96] 288 3 2 3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 9, 12, 16, 18, 24, 32, 36, 48, 96] : List ℕ).toFinset = ({2,4,9,12,16,18,24,32,36,48,96} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src62
end Deletion.AuditData
