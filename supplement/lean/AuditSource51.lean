import AuditCertified
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem src51 : Projects {2,4,8,9,12,18,32,36,48,72,96} 3 2 2 := by
  have h := verified [2, 4, 8, 9, 12, 18, 32, 36, 48, 72, 96] 288 3 2 2 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 8, 9, 12, 18, 32, 36, 48, 72, 96] : List ℕ).toFinset = ({2,4,8,9,12,18,32,36,48,72,96} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms src51
end Deletion.AuditData
