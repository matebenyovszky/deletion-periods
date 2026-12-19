import SecondFrame
import SecondInterpolate
namespace Erdos1189
open Deletion Deletion.Frame Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem secondExplicit {k : ℕ} (hk : 5 ≤ k) :
    log (k:ℝ) / 2 + (eulerMascheroniConstant + 1/2) * log (log (k:ℝ)) -
      (3 + log 144 / 2 + eulerMascheroniConstant * log 2) ≤ maxReciprocalSum k := by
  obtain ⟨x,hx,len,hi,sq⟩ := lastAffordable k hk
  obtain ⟨N,h⟩ := build x hx
  have le : weight 4 ≤ weight x := by
    unfold weight
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  have four : weight 4 = 4 := by decide +kernel
  have v := propagate h.irr (by rw [h.size];omega) (h.size.le.trans len)
  obtain ⟨a,b⟩ := interpolateLog hk hx hi sq
  have gp : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  linarith [secondFrame x N hx,mul_le_mul_of_nonneg_left b gp]

/-- An effective second-order lower estimate valid at every admissible size. -/
theorem secondOrder {k : ℕ} (hk : 5 ≤ k) :
    log (k:ℝ) / 2 + (eulerMascheroniConstant + 1/2) * log (log (k:ℝ)) - 6 ≤
      maxReciprocalSum k := by
  apply le_trans _ (secondExplicit hk)
  have bound : log 144 < 5 := by
    rw [show (144:ℝ) = 2^7*(9/8) by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/8)]
  have g := mul_le_mul_of_nonneg_right eulerMascheroniConstant_lt_two_thirds.le
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith [log_two_lt_d9]
#print axioms secondExplicit
#print axioms secondOrder
end Erdos1189

