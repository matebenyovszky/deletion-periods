import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg07 : ¬ ∃ a, Private {2,3,4,6,8,18,32,36,72} a := by
  have h := impossible [2, 3, 4, 6, 8, 18, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 8, 18, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,6,8,18,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg07

theorem neg08 : ¬ ∃ a, Private {2,3,4,6,9,16,24,48} a := by
  have h := impossible [2, 3, 4, 6, 9, 16, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 9, 16, 24, 48] : List ℕ).toFinset = ({2,3,4,6,9,16,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg08

theorem neg09 : ¬ ∃ a, Private {2,3,4,6,9,18,24,36} a := by
  have h := impossible [2, 3, 4, 6, 9, 18, 24, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 9, 18, 24, 36] : List ℕ).toFinset = ({2,3,4,6,9,18,24,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg09

theorem neg10 : ¬ ∃ a, Private {2,3,4,6,16,18,24,48} a := by
  have h := impossible [2, 3, 4, 6, 16, 18, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 6, 16, 18, 24, 48] : List ℕ).toFinset = ({2,3,4,6,16,18,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg10

theorem neg11 : ¬ ∃ a, Private {2,3,4,8,9,12,18,36} a := by
  have h := impossible [2, 3, 4, 8, 9, 12, 18, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 12, 18, 36] : List ℕ).toFinset = ({2,3,4,8,9,12,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg11

theorem neg12 : ¬ ∃ a, Private {2,3,4,8,9,12,18,32,72} a := by
  have h := impossible [2, 3, 4, 8, 9, 12, 18, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 12, 18, 32, 72] : List ℕ).toFinset = ({2,3,4,8,9,12,18,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg12

theorem neg13 : ¬ ∃ a, Private {2,3,4,8,9,12,32,36,72} a := by
  have h := impossible [2, 3, 4, 8, 9, 12, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 12, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,8,9,12,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg13

end Deletion.AuditData
