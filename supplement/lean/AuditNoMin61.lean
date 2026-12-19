import AuditExclude
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem nm61 : ¬ MIN {2,4,9,12,16,18,24,32,36,48,72,96,144} := by
  have h := noMin [2, 4, 9, 12, 16, 18, 24, 32, 36, 48, 72, 96, 144] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 9, 12, 16, 18, 24, 32, 36, 48, 72, 96, 144] : List ℕ).toFinset = ({2,4,9,12,16,18,24,32,36,48,72,96,144} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms nm61
end Deletion.AuditData
