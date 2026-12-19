import AuditFour
import AuditSource00
import AuditSource01
import AuditSource02
import AuditSource03
import AuditSource04
import AuditSource06
import AuditSource07
import AuditSource12
import AuditSource14
import AuditSource15
import AuditSource16
import AuditSource20
import AuditSource22
import AuditSource26
import AuditSource37
import AuditSource38
import AuditSource39
import AuditSource40
import AuditSource41
import AuditSource43
import AuditSource44
import AuditSource49
import AuditSource51
import AuditSource52
import AuditSource53
import AuditSource54
import AuditSource55
import AuditSource56
import AuditSource57
import AuditSource58
import AuditSource59
import AuditSource60
import AuditSource62
import AuditSource63
import AuditSource68
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem sourceChecks : Remaining35 := ⟨src00,
  src01,
  src02,
  src03,
  src04,
  src06,
  src07,
  src12,
  src14,
  src15,
  src16,
  src20,
  src22,
  src26,
  src37,
  src38,
  src39,
  src40,
  src41,
  src43,
  src44,
  src49,
  src51,
  src52,
  src53,
  src54,
  src55,
  src56,
  src57,
  src58,
  src59,
  src60,
  src62,
  src63,
  src68⟩
theorem allProjections : Projections :=
  ⟨src00,
  src01,
  src02,
  src03,
  src04,
  src06,
  src07,
  src08,
  src12,
  src14,
  src15,
  src16,
  src20,
  src22,
  src26,
  src37,
  src38,
  src39,
  src40,
  src41,
  src43,
  src44,
  src45,
  src49,
  src51,
  src52,
  src53,
  src54,
  src55,
  src56,
  src57,
  src58,
  src59,
  src60,
  src62,
  src63,
  src64,
  src68⟩
theorem deletionSpectrum (cat : Complete 10 starts) (k d : ℕ) :
    Realised k d ↔ (k = 11 ∧ d = 1) ∨ (12 ≤ k ∧ 1 ≤ d ∧ d ≤ k-11) :=
  remaining35 cat sourceChecks k d

theorem deletionThreshold (cat : Complete 10 starts) (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D ∧
        ∀ m ∈ D, ¬ MIN (D.erase m)) ↔ 13 ≤ k :=
  leastConditional cat allProjections k
#print axioms sourceChecks
#print axioms allProjections
#print axioms deletionSpectrum
#print axioms deletionThreshold

end Deletion.AuditData
