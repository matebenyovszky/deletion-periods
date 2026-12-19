import AuditSlice288_0
import AuditSlice288_1
import AuditSlice288_2
import AuditSlice288_3
import AuditSlice288_4
import AuditSlice288_5
import AuditSlice288_6
import AuditSlice288_7
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem done288 : AtPeriod 288 := by
  apply pieces 288 cuts288 pivot288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro B h
  have check : ∀ A ∈ pivot288.powerset, A = ∅ ∨ A = {9} ∨ A = {16} ∨ A = {9,16} ∨ A = {24} ∨ A = {9,24} ∨ A = {16,24} ∨ A = {9,16,24} := by decide +kernel
  rcases check B h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice288_0
  · exact slice288_1
  · exact slice288_2
  · exact slice288_3
  · exact slice288_4
  · exact slice288_5
  · exact slice288_6
  · exact slice288_7
#print axioms done288
end Deletion.AuditData
