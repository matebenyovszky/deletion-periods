import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg14 : ¬ ∃ a, Private {2,3,4,8,9,18,24,32,36} a := by
  have h := impossible [2, 3, 4, 8, 9, 18, 24, 32, 36] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 18, 24, 32, 36] : List ℕ).toFinset = ({2,3,4,8,9,18,24,32,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg14

theorem neg15 : ¬ ∃ a, Private {2,3,4,8,9,18,24,32,72} a := by
  have h := impossible [2, 3, 4, 8, 9, 18, 24, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 18, 24, 32, 72] : List ℕ).toFinset = ({2,3,4,8,9,18,24,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg15

theorem neg16 : ¬ ∃ a, Private {2,3,4,8,9,24,32,36,72} a := by
  have h := impossible [2, 3, 4, 8, 9, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 9, 24, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,8,9,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg16

theorem neg17 : ¬ ∃ a, Private {2,3,4,8,12,18,32,36,72} a := by
  have h := impossible [2, 3, 4, 8, 12, 18, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 12, 18, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,8,12,18,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg17

theorem neg18 : ¬ ∃ a, Private {2,3,4,8,18,24,32,36,72} a := by
  have h := impossible [2, 3, 4, 8, 18, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 8, 18, 24, 32, 36, 72] : List ℕ).toFinset = ({2,3,4,8,18,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg18

theorem neg19 : ¬ ∃ a, Private {2,3,4,9,12,16,24,48} a := by
  have h := impossible [2, 3, 4, 9, 12, 16, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 9, 12, 16, 24, 48] : List ℕ).toFinset = ({2,3,4,9,12,16,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg19

theorem neg20 : ¬ ∃ a, Private {2,3,4,9,12,18,24,36} a := by
  have h := impossible [2, 3, 4, 9, 12, 18, 24, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 3, 4, 9, 12, 18, 24, 36] : List ℕ).toFinset = ({2,3,4,9,12,18,24,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg20

end Deletion.AuditData
