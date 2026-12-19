import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg28 : ¬ ∃ a, Private {2,4,6,8,9,12,18,32,72} a := by
  have h := impossible [2, 4, 6, 8, 9, 12, 18, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 12, 18, 32, 72] : List ℕ).toFinset = ({2,4,6,8,9,12,18,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg28

theorem neg29 : ¬ ∃ a, Private {2,4,6,8,9,12,32,36,72} a := by
  have h := impossible [2, 4, 6, 8, 9, 12, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 12, 32, 36, 72] : List ℕ).toFinset = ({2,4,6,8,9,12,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg29

theorem neg30 : ¬ ∃ a, Private {2,4,6,8,9,18,24,32,36} a := by
  have h := impossible [2, 4, 6, 8, 9, 18, 24, 32, 36] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 18, 24, 32, 36] : List ℕ).toFinset = ({2,4,6,8,9,18,24,32,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg30

theorem neg31 : ¬ ∃ a, Private {2,4,6,8,9,18,24,32,72} a := by
  have h := impossible [2, 4, 6, 8, 9, 18, 24, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 18, 24, 32, 72] : List ℕ).toFinset = ({2,4,6,8,9,18,24,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg31

theorem neg32 : ¬ ∃ a, Private {2,4,6,8,9,24,32,36,72} a := by
  have h := impossible [2, 4, 6, 8, 9, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 9, 24, 32, 36, 72] : List ℕ).toFinset = ({2,4,6,8,9,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg32

theorem neg33 : ¬ ∃ a, Private {2,4,6,8,12,18,32,36,72} a := by
  have h := impossible [2, 4, 6, 8, 12, 18, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 12, 18, 32, 36, 72] : List ℕ).toFinset = ({2,4,6,8,12,18,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg33

theorem neg34 : ¬ ∃ a, Private {2,4,6,8,18,24,32,36,72} a := by
  have h := impossible [2, 4, 6, 8, 18, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 8, 18, 24, 32, 36, 72] : List ℕ).toFinset = ({2,4,6,8,18,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg34

end Deletion.AuditData
