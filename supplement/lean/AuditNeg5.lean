import AuditDeny
namespace Deletion.AuditData
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem neg35 : ¬ ∃ a, Private {2,4,6,9,12,16,24,48} a := by
  have h := impossible [2, 4, 6, 9, 12, 16, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 9, 12, 16, 24, 48] : List ℕ).toFinset = ({2,4,6,9,12,16,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg35

theorem neg36 : ¬ ∃ a, Private {2,4,6,9,12,18,24,36} a := by
  have h := impossible [2, 4, 6, 9, 12, 18, 24, 36] 72 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 9, 12, 18, 24, 36] : List ℕ).toFinset = ({2,4,6,9,12,18,24,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg36

theorem neg37 : ¬ ∃ a, Private {2,4,6,12,16,18,24,48} a := by
  have h := impossible [2, 4, 6, 12, 16, 18, 24, 48] 144 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 6, 12, 16, 18, 24, 48] : List ℕ).toFinset = ({2,4,6,12,16,18,24,48} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg37

theorem neg38 : ¬ ∃ a, Private {2,4,8,9,12,18,24,32,36} a := by
  have h := impossible [2, 4, 8, 9, 12, 18, 24, 32, 36] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 8, 9, 12, 18, 24, 32, 36] : List ℕ).toFinset = ({2,4,8,9,12,18,24,32,36} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg38

theorem neg39 : ¬ ∃ a, Private {2,4,8,9,12,18,24,32,72} a := by
  have h := impossible [2, 4, 8, 9, 12, 18, 24, 32, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 8, 9, 12, 18, 24, 32, 72] : List ℕ).toFinset = ({2,4,8,9,12,18,24,32,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg39

theorem neg40 : ¬ ∃ a, Private {2,4,8,9,12,24,32,36,72} a := by
  have h := impossible [2, 4, 8, 9, 12, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 8, 9, 12, 24, 32, 36, 72] : List ℕ).toFinset = ({2,4,8,9,12,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg40

theorem neg41 : ¬ ∃ a, Private {2,4,8,12,18,24,32,36,72} a := by
  have h := impossible [2, 4, 8, 12, 18, 24, 32, 36, 72] 288 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show ([2, 4, 8, 12, 18, 24, 32, 36, 72] : List ℕ).toFinset = ({2,4,8,12,18,24,32,36,72} : Finset ℕ) by decide +kernel] at h
  exact h
#print axioms neg41

end Deletion.AuditData
