import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src22 : Projects {2,3,6,8,10,15,20,24,30,60} 2 3 2 := by
  have h := verified [2, 3, 6, 8, 10, 15, 20, 24, 30, 60] 120 2 3 2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 10, 15, 20, 24, 30, 60] : List ℕ).toFinset = ({2,3,6,8,10,15,20,24,30,60} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src22
end Deletion.AuditData
