import FrameLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Deletion.Frame
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Finset

/-- Rational tangent upper bounds at powers of two. -/
def tangent (p a : ℕ) : ℚ := a * (694/1000:ℚ) + (p:ℚ)/2^a - 1
def scale (p : ℕ) := if p ≤ 2 then 1 else if p ≤ 5 then 2 else if p ≤ 8 then 3 else 4

theorem upperLog (p a : ℕ) (hp : 0 < p) : Real.log (p:ℝ) ≤ (tangent p a : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < p/2^a by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at h
  have hh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 694/1000 by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) a)
  unfold tangent
  push_cast
  linarith

def saved (q : ℕ) : ℚ :=
  if IsPrimePow q then (harmonic q.minFac - tangent q.minFac (scale q.minFac)) / q else 0

theorem bonus : (2:ℚ)/3 ≤ ∑ q ∈ range 14, saved q := by decide +kernel

theorem improve (x N : ℕ) (hx : 13 ≤ x) :
    (2:ℝ)/3 + (Real.log (x:ℝ) - 1 + 1/(x:ℝ)) ≤ (reciprocal (frame x N) : ℝ) := by
  let f (q : ℕ) : ℝ := if q < 14 then (saved q : ℝ) else 0
  have he : (∑ q ∈ range (x+1), f q) = ((∑ q ∈ range 14, saved q : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    rw [← sum_subset (show range 14 ⊆ range (x+1) by exact range_mono (by omega))
      (show ∀ q ∈ range (x+1), q ∉ range 14 → f q = 0 by
        intro q _ hn
        exact if_neg (fun h => hn (mem_range.mpr h)))]
    exact sum_congr rfl (fun q hq => if_pos (mem_range.mp hq))
  have small : (2:ℝ)/3 ≤ ∑ q ∈ range (x+1), f q := by
    rw [he]
    have hb : (↑((2:ℚ)/3) : ℝ) ≤ ((∑ q ∈ range 14, saved q : ℚ):ℝ) := Rat.cast_le.mpr bonus
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hb
    exact hb
  refine (add_le_add_left small _).trans (extra x N f (by omega) ?_)
  intro q
  by_cases lt : q < 14
  · rw [show f q = (saved q:ℝ) from if_pos lt]
    by_cases h : IsPrimePow q
    · have eq : (∑ t ∈ batch q, (t:ℝ)⁻¹) = (reciprocal (batch q):ℝ) := by
        simp only [reciprocal,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      rw [eq,batchReciprocal h,if_pos h,saved,if_pos h]
      push_cast
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [upperLog q.minFac (scale q.minFac) (Nat.minFac_pos q)]
    · rw [saved,if_neg h,Rat.cast_zero,zero_add]
      exact batchLogReal q
  · rw [show f q = 0 from if_neg lt,zero_add]
    exact batchLogReal q

#print axioms bonus
#print axioms improve
end Deletion.Frame
