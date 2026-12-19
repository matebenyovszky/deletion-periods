import LowerLimit
import DigitBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Erdos1189.Upper
open Finset Deletion Real
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem retainedWeight {D P : Finset ℕ} (g : Good D) (mi : MIN D)
    (sub : P ⊆ (D.lcm id).primeFactors) :
    (∑ p ∈ P, (p-1)) + 1 ≤ D.card := by
  refine le_trans (Nat.add_le_add_right ?_ 1) (Digit.jenkinSimpson g mi)
  unfold Digit.F
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro p h
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp (sub h)
  exact Nat.le_mul_of_pos_left _ (pr.factorization_pos_of_dvd nz dv)

theorem retained {D P : Finset ℕ} (g : Good D) (mi : MIN D)
    (sub : P ⊆ (D.lcm id).primeFactors) {c : ℝ} (pos : 0 < c)
    (big : ∀ p ∈ P, c * D.card ≤ (p:ℝ)*p) :
    ∑ p ∈ P, (p:ℝ)⁻¹ ≤ 2/c := by
  have wt := retainedWeight g mi sub
  have dp : (0:ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  apply (mul_le_mul_iff_right₀ (mul_pos pos dp)).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, (2:ℝ) * ((p-1:ℕ):ℝ) := by
      apply sum_le_sum
      intro p h
      have pr := (Nat.mem_primeFactors.mp (sub h)).1
      have pp : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
      have lo : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
      have m := mul_le_mul_of_nonneg_right (big p h) (inv_nonneg.mpr pp.le)
      rw [mul_assoc (p:ℝ),mul_inv_cancel₀ pp.ne',mul_one] at m
      rw [Nat.cast_sub pr.one_le,Nat.cast_one]
      linarith
    _ = 2 * ((∑ p ∈ P, (p-1) : ℕ):ℝ) := by rw [← mul_sum,Nat.cast_sum]
    _ ≤ 2 * D.card := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Nat.cast_le.mpr (by omega)
    _ = _ := by field_simp
#print axioms retainedWeight
#print axioms retained
end Erdos1189.Upper
