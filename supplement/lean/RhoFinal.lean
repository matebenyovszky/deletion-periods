import RhoIf
import AuditFinal
namespace Deletion.Rho
open Finset AuditData
set_option autoImplicit false

theorem sixIff (D : Finset ℕ) :
    D ∈ six ↔ Good D ∧ D.card = 11 ∧ MIN D ∧ Reducible D :=
  sixIfOne done120 D

theorem notTen : ¬ Occurs 11 10 := notTenIfOne done120

theorem fullSpectrum (k r : ℕ) :
    Occurs k r ↔ (5 ≤ k ∧ r = k) ∨ (k = 11 ∧ r = 9) ∨ (12 ≤ k ∧ 9 ≤ r ∧ r ≤ k) :=
  spectrumIfOne done120 k r

#print axioms sixIff
#print axioms notTen
#print axioms fullSpectrum
end Deletion.Rho

