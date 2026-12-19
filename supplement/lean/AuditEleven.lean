import AuditFour
import AuditNine144
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem catNine : Complete 9 small := by
  apply nineLeft
  intro D g eq mi inc per
  have sub := (candidatePeriods g (by omega) mi inc).2.1
  rw [per] at sub
  exact finishTest (N:=144) (by decide) (by decide +kernel) (by decide +kernel)
    D sub mi inc (nine144 D (mem_powersetCard.mpr ⟨sub,eq⟩)
      (eligible (cuts:=cuts144) (by decide +kernel) mi per))

theorem unconditionalNine : Audit 9 10 small.toFinset small.toFinset := auditNine catNine

theorem singleEleven {D : Finset ℕ} (g : Good D) (mi : MIN D)
    (red : Reducible D) (sz : D.card ≤ 11) : ∃ m ∈ D, MIN (D.erase m) := by
  have big : 10 < D.card := lt_of_not_ge (fun h => noShortDirect g h mi red)
  obtain ⟨V,sub,mv,lb⟩ := largeSubset unconditionalNine g (by omega) mi red
  exact singleOfLarge ⟨V,sub,mv,by omega⟩

theorem exactThroughEleven {k d : ℕ} (smallSize : k ≤ 11) :
    Realised k d ↔ k = 11 ∧ d = 1 := by
  constructor
  · rintro ⟨D,rfl,h⟩
    have big : 10 < D.card := lt_of_not_ge (fun le => noShortDirect h.1 le h.2.1 h.reducible)
    obtain ⟨T,ts,_,eq⟩ := h.2.2.1
    have lt := card_lt_card ts
    have hi := upper unconditionalNine (by omega) h
    omega
  · rintro ⟨rfl,rfl⟩
    exact oneAtEleven

#print axioms catNine
#print axioms unconditionalNine
#print axioms singleEleven
#print axioms exactThroughEleven
end Deletion.AuditData
