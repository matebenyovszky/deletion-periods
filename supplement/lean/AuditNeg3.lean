import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg21 : ¬ ∃ a, Private {2,3,4,12,16,18,24,48} a := by
  have h := impossible [2, 3, 4, 12, 16, 18, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 12, 16, 18, 24, 48] : List ℕ).toFinset = ({2,3,4,12,16,18,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg21

theorem neg22 : ¬ ∃ a, Private {2,3,5,6,8,10,15,20,30,60} a := by
  have h := impossible [2, 3, 5, 6, 8, 10, 15, 20, 30, 60] 120 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 5, 6, 8, 10, 15, 20, 30, 60] : List ℕ).toFinset = ({2,3,5,6,8,10,15,20,30,60} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg22

theorem neg23 : ¬ ∃ a, Private {2,3,6,8,9,12,18,36} a := by
  have h := impossible [2, 3, 6, 8, 9, 12, 18, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 9, 12, 18, 36] : List ℕ).toFinset = ({2,3,6,8,9,12,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg23

theorem neg24 : ¬ ∃ a, Private {2,3,6,8,9,16,18,24,36} a := by
  have h := impossible [2, 3, 6, 8, 9, 16, 18, 24, 36] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 9, 16, 18, 24, 36] : List ℕ).toFinset = ({2,3,6,8,9,16,18,24,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg24

theorem neg25 : ¬ ∃ a, Private {2,3,6,8,9,18,24,27,36} a := by
  have h := impossible [2, 3, 6, 8, 9, 18, 24, 27, 36] 216 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 9, 18, 24, 27, 36] : List ℕ).toFinset = ({2,3,6,8,9,18,24,27,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg25

theorem neg26 : ¬ ∃ a, Private {2,3,6,8,9,18,24,36,48} a := by
  have h := impossible [2, 3, 6, 8, 9, 18, 24, 36, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 6, 8, 9, 18, 24, 36, 48] : List ℕ).toFinset = ({2,3,6,8,9,18,24,36,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg26

theorem neg27 : ¬ ∃ a, Private {2,4,6,8,9,12,18,36} a := by
  have h := impossible [2, 4, 6, 8, 9, 12, 18, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 12, 18, 36] : List ℕ).toFinset = ({2,4,6,8,9,12,18,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg27

end Deletion.AuditData
