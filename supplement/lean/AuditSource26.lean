import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src26 : Projects {2,3,6,8,18,24,27,36,54,108} 2 3 2 := by
  have h := verified [2, 3, 6, 8, 18, 24, 27, 36, 54, 108] 216 2 3 2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 18, 24, 27, 36, 54, 108] : List ℕ).toFinset = ({2,3,6,8,18,24,27,36,54,108} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src26
end Deletion.AuditData
