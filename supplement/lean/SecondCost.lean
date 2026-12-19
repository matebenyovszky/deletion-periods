import Triangular
import Mathlib.NumberTheory.Chebyshev
namespace Deletion.Frame
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem price {p x : ℝ} (hp : 2 ≤ p) (le : p ≤ x) :
    (p-1) * log x ≤ 3*x * log p := by
  have pos : 0 < p := by linarith
  have xp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (div_pos xp pos)
  rw [log_div xp.ne' pos.ne'] at h
  have z := mul_le_mul_of_nonneg_right h pos.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at z
  have l : 1/2 ≤ log p := by linarith [log_two_gt_d9,log_le_log (by norm_num) hp]
  linarith [mul_le_mul_of_nonneg_right le (show 0 ≤ log p by linarith),
    mul_le_mul_of_nonneg_left l xp.le,log_nonneg (show 1 ≤ x by linarith)]

theorem costBound (x : ℕ) :
    (weight x:ℝ) * log (x:ℝ) ≤ 18 * (x:ℝ)^2 := by
  have xp : 0 ≤ (x:ℝ) := Nat.cast_nonneg x
  have est := Chebyshev.psi_le_const_mul_self xp
  have four : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  calc
    _ ≤ 3*(x:ℝ) * Chebyshev.psi (x:ℝ) := by
      rw [weight,Nat.cast_sum,sum_mul,Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,
        Nat.range_eq_Icc_zero_sub_one (x+1) (by omega : x+1 ≠ 0),Nat.add_sub_cancel,mul_sum]
      apply sum_le_sum
      intro q hq
      rw [ArithmeticFunction.vonMangoldt_apply]
      by_cases h : IsPrimePow q
      · obtain ⟨p,j,hp,hj,e⟩ := (isPrimePow_nat_iff _).mp h
        have b : 2 ≤ q.minFac := by rw [← e,hp.pow_minFac hj.ne'];exact hp.two_le
        have a : 0 < q := by rw [← e];exact pow_pos hp.pos _
        have le := (Nat.minFac_le a).trans (mem_Icc.mp hq).2
        rw [if_pos h,if_pos h,Nat.cast_sub (by omega : 1 ≤ q.minFac),Nat.cast_one]
        exact price (by exact_mod_cast b) (by exact_mod_cast le)
      · simp [h]
    _ ≤ 3*(x:ℝ) * ((log 4 + 4)*x) := mul_le_mul_of_nonneg_left est (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right four (sq_nonneg (x:ℝ))]

#print axioms price
#print axioms costBound
end Deletion.Frame

