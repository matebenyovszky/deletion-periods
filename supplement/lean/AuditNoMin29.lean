import AuditExclude
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 65536

theorem nm29 : ¬ MIN {2,3,8,9,12,16,18,24,36,48,72,144} := by
  have h := noMin [2, 3, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 8, 9, 12, 16, 18, 24, 36, 48, 72, 144] : List ℕ).toFinset = ({2,3,8,9,12,16,18,24,36,48,72,144} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms nm29
end Deletion.AuditData
