import AuditTwo
import AuditDone288
namespace Deletion.AuditData
set_option autoImplicit false

theorem oneLeft (p120 : AtPeriod 120) : Complete 10 starts :=
  twoLeft p120 done288

theorem exactIfOne (p120 : AtPeriod 120) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  exactIfTwo p120 done288 k d

theorem thresholdIfOne (p120 : AtPeriod 120) (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
        ∀ m ∈ D, ¬ MIN (D.erase m)) ↔ 13 ≤ k :=
  thresholdIfTwo p120 done288 k
#print axioms oneLeft
#print axioms exactIfOne
#print axioms thresholdIfOne
end Deletion.AuditData

