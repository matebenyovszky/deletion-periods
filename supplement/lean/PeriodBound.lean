import DigitBound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
namespace Deletion.Digit
set_option autoImplicit false
open Finset

theorem periodBound {N : ℕ} (nz : N ≠ 0) : N ≤ 2 ^ F N := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (Nat.prod_factorization_pow_eq_self nz).symm
    _ ≤ ∏ p ∈ N.primeFactors, (2:ℕ) ^ (N.factorization p * (p-1)) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have pos := (Nat.mem_primeFactors.mp hp).1.pos
      have h := Nat.lt_pow_self (n:=p-1) (by decide : 1 < 2)
      rw [Nat.mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ F N := by rw [F,Finset.prod_pow_eq_pow_sum]

theorem smallPeriod {D : Finset ℕ} (g : Good D) (mi : MIN D)
    (red : Reducible D) (small : D.card ≤ 10) :
    D.lcm id ≤ 256 ∧ F (D.lcm id) ≤ 8 := by
  have b := reducibleBound g mi red
  exact ⟨(periodBound (nonzero g)).trans (Nat.pow_le_pow_right (by decide) (by omega : F (D.lcm id) ≤ 8)),by omega⟩

#print axioms periodBound
#print axioms smallPeriod
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def divisors (n : ℕ) := (range (n+1)).filter fun m => 1 < m ∧ m ∣ n
def nine : Finset ℕ := {24,36,48,60,72,96,108,144,192}

theorem screen : ∀ i : Fin 257, 0 < i.val →
    F i.val + 2 ≤ 10 → F i.val + 2 ≤ (divisors i.val).card → i.val ∈ nine := by
  decide +kernel

theorem periods {D : Finset ℕ} (g : Good D) (mi : MIN D)
    (red : Reducible D) (small : D.card ≤ 10) :
    D.lcm id ∈ nine ∧ D ⊆ divisors (D.lcm id) ∧ F (D.lcm id) + 2 ≤ D.card := by
  have pos := Nat.pos_of_ne_zero (nonzero g)
  have sub : D ⊆ divisors (D.lcm id) := by
    intro m hm
    have d : m ∣ D.lcm id := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d)),g _ hm,d⟩
  have b := reducibleBound g mi red
  have le := (smallPeriod g mi red small).1
  exact ⟨screen ⟨D.lcm id,by omega⟩ pos (b.trans small) (b.trans (card_le_card sub)),sub,b⟩

/-- Count raw (period, subset) choices before requiring exact lcm or coverage. -/
theorem rawCount :
    (∑ n ∈ nine, ∑ k ∈ range 11, if F n + 2 ≤ k then (divisors n).card.choose k else 0) =
      1453 := by decide +kernel

#print axioms periods
#print axioms rawCount
end Deletion.Digit
