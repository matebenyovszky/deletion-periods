import AuditOne
import AuditDone120
namespace Deletion.AuditData
set_option autoImplicit false

theorem fullCatalogue : Complete 10 starts := oneLeft done120

theorem exactSpectrum (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  exactIfOne done120 k d

theorem exactThreshold (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
        ∀ m ∈ D, ¬ MIN (D.erase m)) ↔ 13 ≤ k :=
  thresholdIfOne done120 k
#print axioms fullCatalogue
#print axioms exactSpectrum
#print axioms exactThreshold
end Deletion.AuditData

