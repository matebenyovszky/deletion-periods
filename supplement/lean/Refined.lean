import ThroughEight
import Capacity

namespace Deletion.Digit
set_option autoImplicit false
open Finset

/-- Two further necessary tests for an actual minimal covering
assignment, independent of the assignment used after a deletion. -/
def passes (n : ℕ) (D : Finset ℕ) : Prop :=
  (¬ (2 ∈ D ∧ 3 ∈ D ∧ 6 ∈ D ∧ 8 ∈ D ∧ 24 ∈ D ∧ 16 ∈ D ∧ (4 ∈ D ∨ 12 ∈ D))) ∧
  ∀ e : ℕ, 0 < e → e ∣ n → e < n → n/e ≤ ∑ m ∈ D, cap e (n/e) m

theorem passesOfMin {D : Finset ℕ} (mi : MIN D) : passes (D.lcm id) D := by
  constructor
  · rintro ⟨a,b,c,d,e,f,h⟩
    exact sixObstruction mi a b c d e f h
  · intro e ep dv lt
    have eq := (Nat.mul_div_cancel' dv).symm
    have wp : 1 < D.lcm id / e := by
      by_contra no
      have h := Nat.mul_le_mul_left e (show D.lcm id / e ≤ 1 by omega)
      rw [← eq, Nat.mul_one] at h
      omega
    exact capacityMin mi ep wp eq

/-- The outstanding part of the proof. -/
def Refined : Prop :=
  ∀ n ∈ remaining, ∀ D ∈ (divisors n).powerset,
    F n + 2 ≤ D.card → 9 ≤ D.card → D.card ≤ 10 → D.lcm id = n →
      ¬ Five.D ⊆ D → passes n D → ¬ Bad n D

theorem refinedThreshold :
    Refined ↔ ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  rw [← residualThreshold]
  constructor
  · intro test n hn D sub b lo hi eq ns bad
    have g : Good D := fun _ h => (mem_filter.mp (mem_powerset.mp sub h)).2.1
    subst n
    have mi := (restore bad (Nat.pos_of_ne_zero (nonzero g)) (fun _ hm => dvd_lcm hm)).1
    exact test _ hn _ sub b lo hi rfl ns (passesOfMin mi) bad
  · intro test n hn D sub b lo hi eq ns _
    exact test _ hn _ sub b lo hi eq ns

#print axioms passesOfMin
#print axioms refinedThreshold
end Deletion.Digit
