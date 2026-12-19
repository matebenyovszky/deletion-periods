import RhoDouble
import RhoGrow
namespace Deletion.Rho
set_option autoImplicit false
variable {k r : ℕ}

theorem fromTwelve (hk : 12 ≤ k) : Occurs k r ↔ 9 ≤ r ∧ r ≤ k := by
  constructor
  · intro h
    have := necessary h
    omega
  · rintro ⟨lo,hi⟩
    by_cases eq : r = k
    · rw [eq]; exact diagonal (by omega)
    by_cases low : r ≤ 10
    · rcases (show r = 9 ∨ r = 10 by omega) with rfl|rfl
      · exact allNine (by omega)
      · have h := increase (allNine (show 11 ≤ k-1 by omega))
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact high (by omega) (by omega)

theorem rhoSpectrum (ne : (k,r) ≠ (11,10)) :
    Occurs k r ↔ (5 ≤ k ∧ r = k) ∨ (k = 11 ∧ r = 9) ∨ (12 ≤ k ∧ 9 ≤ r ∧ r ≤ k) := by
  by_cases a : k ≤ 10
  · rw [throughTen a]; omega
  by_cases b : 12 ≤ k
  · rw [fromTwelve b]; omega
  have e : k = 11 := by omega
  subst k
  have h : r ≠ 10 := fun eq => ne (by rw [eq])
  constructor
  · intro mem
    have := necessary mem
    omega
  · intro rhs
    rcases (show r = 9 ∨ r = 11 by omega) with rfl|rfl
    · exact allNine (by decide)
    · exact diagonal (by decide)
#print axioms fromTwelve
#print axioms rhoSpectrum
end Deletion.Rho

