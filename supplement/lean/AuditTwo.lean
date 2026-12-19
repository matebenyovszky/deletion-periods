import AuditProjections
import AuditEleven
import AuditTen144
import AuditDone216
namespace Deletion.AuditData
set_option autoImplicit false

theorem twoLeft (p120 : AtPeriod 120) (p288 : AtPeriod 288) : Complete 10 starts :=
  fourLeft p120 done144 done216 p288

theorem exactIfTwo (p120 : AtPeriod 120) (p288 : AtPeriod 288) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  deletionSpectrum (twoLeft p120 p288) k d

theorem thresholdIfTwo (p120 : AtPeriod 120) (p288 : AtPeriod 288) (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
        ∀ m ∈ D, ¬ MIN (D.erase m)) ↔ 13 ≤ k :=
  deletionThreshold (twoLeft p120 p288) k

#print axioms twoLeft
#print axioms exactIfTwo
#print axioms thresholdIfTwo
end Deletion.AuditData
