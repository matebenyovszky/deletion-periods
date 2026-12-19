import AuditSlice120_0
import AuditSlice120_1
import AuditSlice120_2
import AuditSlice120_3
import AuditSlice120_4
import AuditSlice120_5
import AuditSlice120_6
import AuditSlice120_7
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem done120 : AtPeriod 120 := by
  apply pieces 120 cuts120 pivot120 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro B h
  have check : ∀ A ∈ pivot120.powerset, A = ∅ ∨ A = {5} ∨ A = {15} ∨ A = {5,15} ∨ A = {30} ∨ A = {5,30} ∨ A = {15,30} ∨ A = {5,15,30} := by decide +kernel
  rcases check B h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice120_0
  · exact slice120_1
  · exact slice120_2
  · exact slice120_3
  · exact slice120_4
  · exact slice120_5
  · exact slice120_6
  · exact slice120_7
#print axioms done120
end Deletion.AuditData
