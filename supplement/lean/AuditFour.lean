import AuditDone36
import AuditDone60
import AuditDone72
import AuditDone90
import AuditDone108
import AuditLeast
namespace Deletion.AuditData
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem fourLeft (h120 : AtPeriod 120) (h144 : AtPeriod 144)
    (h216 : AtPeriod 216) (h288 : AtPeriod 288) : Complete 10 starts := by
  apply byPeriod
  intro N h
  simp only [periods,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact done36
  · exact done60
  · exact done72
  · exact done90
  · exact done108
  · exact h120
  · exact h144
  · exact h216
  · exact h288

theorem nineLeft (h144 : ∀ D : Finset ℕ, Good D → D.card = 9 → MIN D →
    (∃ r, Private D r ∧ ¬ Covers D r) → D.lcm id = 144 → D ∈ starts) :
    Complete 9 small := by
  intro D g le mi inc
  obtain ⟨per,_,wt⟩ := candidatePeriods g (by omega) mi inc
  have check : ∀ T ∈ starts, T.card ≤ 9 → T ∈ small := by decide +kernel
  apply check _ _ le
  have few : ∀ N ∈ periods, Digit.F N + 1 ≤ 9 →
      N = 36 ∨ N = 60 ∨ N = 72 ∨ N = 108 ∨ (N = 144 ∧ Digit.F N = 8) := by decide +kernel
  rcases few _ per (wt.trans le) with h|h|h|h|⟨h,hw⟩
  · exact done36 D g (by omega) mi inc h
  · exact done60 D g (by omega) mi inc h
  · exact done72 D g (by omega) mi inc h
  · exact done108 D g (by omega) mi inc h
  · exact h144 D g (by omega) mi inc h

#print axioms fourLeft
#print axioms nineLeft
end Deletion.AuditData
