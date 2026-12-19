import SecondGain
namespace Deletion.Frame
open Finset Real
set_option autoImplicit false

theorem totalError (x : ℕ) (hx : 1 ≤ x) :
    ∑ p ∈ (x+1).primesBelow, gap p ≤ 1 - (x:ℝ)⁻¹ := by
  induction x,hx using Nat.le_induction with
  | base => rw [show (1+1:ℕ).primesBelow = ∅ by decide];norm_num
  | succ x hx ih =>
    rw [Nat.primesBelow] at ih ⊢
    rw [sum_filter] at ih
    rw [sum_filter,sum_range_succ]
    have h : (if (x+1).Prime then gap (x+1) else 0) ≤ gap (x+1) := by
      split
      · exact le_rfl
      · exact le_trans (by positivity) (gapLe (by omega))
    apply (add_le_add ih h).trans
    unfold gap
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith

theorem secondFrame (x N : ℕ) (hx : 4 ≤ x) :
    log (x:ℝ) + eulerMascheroniConstant * log (log (x:ℝ)) - 3 ≤
      (reciprocal (frame x N) : ℝ) := by
  have h := extra x N gain hx gainBatch
  have eq : ∑ p ∈ range (x+1), gain p =
      eulerMascheroniConstant * (∑ p ∈ (x+1).primesBelow, log (factor p)) -
      2 * ∑ p ∈ (x+1).primesBelow, gap p := by
    unfold gain Nat.primesBelow
    rw [mul_sum,mul_sum,← sum_sub_distrib,sum_filter]
  rw [eq] at h
  have g : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have z := mul_le_mul_of_nonneg_left (finiteProduct x (by omega)) g
  rw [one_div] at h
  linarith [totalError x (by omega),show 0 ≤ (x:ℝ)⁻¹ by positivity]
#print axioms totalError
#print axioms secondFrame
end Deletion.Frame

