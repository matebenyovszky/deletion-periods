import ExtremalFamily
import PeriodBound

namespace Deletion.Extremal
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {n a : ℕ} {S D : Finset ℕ}

/-- A period containing the extremal modulus cannot be a proper multiple:
the general digit bound is already strictly below twice that modulus. -/
theorem exactPeriod (g : Good D) (mi : MIN D)
    (sz : D.card = a+3) (top : 3*2^a ∈ D) : D.lcm id = 3*2^a := by
  have js := jenkinSimpson g mi
  have hi := (periodBound (nonzero g)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show F (D.lcm id) ≤ a+2 by omega))
  rw [pow_add] at hi
  have dv : 3*2^a ∣ D.lcm id := dvd_lcm top
  have pos := Nat.pos_of_ne_zero (nonzero g)
  have lo := Nat.le_of_dvd pos dv
  have nz := Nat.two_pow_pos a
  by_contra ne
  have less : 3*2^a < D.lcm id := by omega
  have more := Nat.le_of_dvd (Nat.sub_pos_of_lt less) (Nat.dvd_sub dv (dvd_refl _))
  omega

theorem extremalIrr (g : Good D) (mi : MIN D)
    (sz : D.card = a+3) (top : 3*2^a ∈ D) : IRR D :=
  (BinaryTail.rigidity Nat.prime_three (by decide : Odd 3) g mi
    (exactPeriod g mi sz top)).2

theorem familyPeriod (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a) :
    (family n a S).lcm id = n*2^a := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro m hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      have le : j ≤ a := (mem_insert.mp hj).elim (fun h => h.le)
        (fun h => (mem_range.mp (sub h)).le)
      exact mul_dvd_mul (dvd_refl n) (Nat.pow_dvd_pow 2 le)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      have le := mem_range.mp (mem_filter.mp hj).1
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show j ≤ a by omega)) n
  · exact dvd_lcm ((mixed hn odd).mpr (Or.inl rfl))

theorem familyGood (hn : 1 < n) : Good (family n a S) := by
  intro m hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact hn.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (mem_filter.mp hj).2.1.ne'

theorem primeCandidate (hp : n.Prime) (odd : Odd n) (sub : S ⊆ range a)
    (mi : MIN (family n a S)) :
    (family n a S).card = a+n ∧ IRR (family n a S) :=
  BinaryTail.rigidity hp odd (familyGood hp.one_lt) mi (familyPeriod hp.one_lt odd sub)

#print axioms exactPeriod
#print axioms extremalIrr
#print axioms familyPeriod
#print axioms familyGood
#print axioms primeCandidate
end Deletion.Extremal
