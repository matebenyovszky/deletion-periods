import AuditRemaining
import AuditSource08
import AuditSource45
import AuditSource64
namespace Deletion.AuditData
set_option autoImplicit false

theorem auditNine (cat : Complete 9 small) :
    Audit 9 10 small.toFinset small.toFinset :=
  smallAudit cat src08 src45 src64

theorem noShort (cat : Complete 9 small) {D : Finset ℕ}
    (good : Good D) (size : D.card ≤ 10) (mi : MIN D) : ¬ Reducible D := by
  intro red
  by_cases big : 10 ≤ D.card
  · obtain ⟨V,sub,_,gt⟩ := largeSubset (auditNine cat) good big mi red
    have := Finset.card_lt_card sub
    omega
  obtain ⟨T,ts,c,ct⟩ := red
  obtain ⟨V,vs,vm⟩ := extractMinimal ct
  have vsub : V ⊂ D := ⟨Finset.Subset.trans vs ts.1,
    fun h => ts.2 (Finset.Subset.trans h vs)⟩
  have lt := Finset.card_lt_card vsub
  obtain ⟨a,ma⟩ := mi
  have mem := cat V (fun n hn => good n (vsub.1 hn)) (by omega) ⟨c,vm⟩
    ⟨a,restrict ma vsub.1,incomplete ma vsub⟩
  have := smallSize V mem
  omega

#print axioms auditNine
#print axioms noShort
end Deletion.AuditData
