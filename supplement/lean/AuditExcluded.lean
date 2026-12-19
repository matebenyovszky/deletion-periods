import AuditRemaining
import AuditNoMin05
import AuditNoMin29
import AuditNoMin42
import AuditNoMin61
import AuditNoMin71
namespace Deletion.AuditData
set_option autoImplicit false
theorem exclusions : Exclusions := ⟨nm05,nm29,nm42,nm61,nm71⟩

theorem reduced (cat : Complete 10 starts) (pr : Projections) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  remaining cat pr exclusions k d

#print axioms exclusions
#print axioms reduced
end Deletion.AuditData
