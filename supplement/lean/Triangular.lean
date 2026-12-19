import ErdosBridge
import Frame
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Deletion.Frame
set_option autoImplicit false
open Finset Erdos1189

theorem triangular (x : ℕ) : 2 * weight x ≤ x * (x-1) := by
  induction x with
  | zero => decide +kernel
  | succ x ih =>
    have step : weight (x+1) ≤ weight x + x := by
      unfold weight
      rw [sum_range_succ]
      have : (x+1).minFac ≤ x+1 := Nat.minFac_le (Nat.succ_pos x)
      split <;> omega
    rw [Nat.add_sub_cancel]
    cases x with
    | zero => simp at ih; omega
    | succ y =>
      rw [Nat.add_sub_cancel] at ih
      nlinarith

theorem chooseSize (k : ℕ) (hk : 40 ≤ k) :
    ∃ x : ℕ, 13 ≤ x ∧ 1 + weight x ≤ k ∧ 2*k ≤ x*(x+1) := by
  have ex : ∃ x : ℕ, 13 ≤ x ∧ 2*k ≤ x*(x+1) := ⟨k,by omega,by nlinarith⟩
  let x := Nat.find ex
  obtain ⟨big,up⟩ := Nat.find_spec ex
  refine ⟨x,big,?_,up⟩
  change 13 ≤ x at big
  by_cases eq : x = 13
  · rw [eq]
    exact le_trans (by decide +kernel : 1 + weight 13 ≤ 40) hk
  have low := Nat.find_min ex (show x-1 < x by omega)
  have old : (x-1)*x < 2*k := by
    by_contra! h
    exact low ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)]⟩
  rw [Nat.mul_comm] at old
  have := triangular x
  omega

theorem interpolate {k x : ℕ} (kp : 0 < k) (xp : 0 < x) (hi : 2*k ≤ x*(x+1)) :
    Real.log (k:ℝ) / 2 + Real.log 2 / 2 + 1/(2*(x:ℝ)) ≤
      Real.log (x:ℝ) + 1/(x:ℝ) := by
  have a : 0 < (x:ℝ) := Nat.cast_pos.mpr xp
  have b : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have h := Real.log_le_log (show (0:ℝ) < 2*k by positivity)
    (show (2:ℝ)*k ≤ (x:ℝ)*(x+1) by exact_mod_cast hi)
  have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/(x:ℝ) by positivity)
  have eq : (x:ℝ)+1 = (x:ℝ)*(1+1/(x:ℝ)) := by rw [mul_add,mul_one,mul_div_cancel₀ _ a.ne']
  rw [Real.log_mul (by norm_num) b.ne', Real.log_mul a.ne' (by positivity),eq,
      Real.log_mul a.ne' (by positivity)] at h
  rw [show (1:ℝ)/(2*(x:ℝ)) = 1/(x:ℝ)/2 by ring]
  linarith

theorem propagate {D : Finset ℕ} {k : ℕ} (irr : IRR D) (size : 5 ≤ D.card)
    (le : D.card ≤ k) : (reciprocal D : ℝ) ≤ maxReciprocalSum k := by
  induction k,le using Nat.le_induction with
  | base =>
    obtain ⟨s,a⟩ := attained _ size
    rw [maximum_eq a]
    exact Rat.cast_le.mpr (a.2 D irr rfl)
  | succ n len ih => exact ih.trans (monoStrong (size.trans len)).le

#print axioms triangular
#print axioms chooseSize
#print axioms interpolate
#print axioms propagate
end Deletion.Frame
