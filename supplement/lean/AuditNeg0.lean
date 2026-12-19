import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg00 : ¬ ∃ a, Private {2,3,4,6,9,16,18,36} a := by
  have h := impossible [2, 3, 4, 6, 9, 16, 18, 36] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 9, 16, 18, 36] : List ℕ).toFinset = ({2,3,4,6,9,16,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg00

theorem neg01 : ¬ ∃ a, Private {2,3,4,9,12,16,18,36} a := by
  have h := impossible [2, 3, 4, 9, 12, 16, 18, 36] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 9, 12, 16, 18, 36] : List ℕ).toFinset = ({2,3,4,9,12,16,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg01

theorem neg02 : ¬ ∃ a, Private {2,3,6,8,9,12,24} a := by
  have h := impossible [2, 3, 6, 8, 9, 12, 24] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 9, 12, 24] : List ℕ).toFinset = ({2,3,6,8,9,12,24} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg02

theorem neg03 : ¬ ∃ a, Private {2,4,6,9,12,16,18,36} a := by
  have h := impossible [2, 4, 6, 9, 12, 16, 18, 36] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 9, 12, 16, 18, 36] : List ℕ).toFinset = ({2,4,6,9,12,16,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg03

theorem neg04 : ¬ ∃ a, Private {2,3,4,6,8,9,18,36} a := by
  have h := impossible [2, 3, 4, 6, 8, 9, 18, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 8, 9, 18, 36] : List ℕ).toFinset = ({2,3,4,6,8,9,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg04

theorem neg05 : ¬ ∃ a, Private {2,3,4,6,8,9,18,32,72} a := by
  have h := impossible [2, 3, 4, 6, 8, 9, 18, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 8, 9, 18, 32, 72] : List ℕ).toFinset = ({2,3,4,6,8,9,18,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg05

theorem neg06 : ¬ ∃ a, Private {2,3,4,6,8,9,32,36,72} a := by
  have h := impossible [2, 3, 4, 6, 8, 9, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 8, 9, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,6,8,9,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg06

end Deletion.AuditData
