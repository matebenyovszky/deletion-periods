import Triangular
import Margins
namespace Erdos1189
set_option autoImplicit false
open Deletion Deletion.Frame Finset

theorem small5 {k : ℕ} (a : 5 ≤ k) (b : k < 15) :
    Real.log (k:ℝ) / 2 < maxReciprocalSum k := by
  have sz : Five.D.card = 5 := by decide +kernel
  have v := propagate Five.irr (by omega) (by omega : Five.D.card ≤ k)
  have eq : reciprocal Five.D = 4/3 := by decide +kernel
  rw [eq] at v
  push_cast at v
  have hi := Real.log_le_log (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))
    (show (k:ℝ) ≤ (2:ℝ)^4*(7/8) by
      have h : (k:ℝ) ≤ 14 := by exact_mod_cast (show k ≤ 14 by omega)
      linarith)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at hi
  norm_num at hi
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8),Real.log_two_lt_d9]

theorem small15 {k : ℕ} (a : 15 ≤ k) (b : k < 40) :
    Real.log (k:ℝ) / 2 < maxReciprocalSum k := by
  obtain ⟨N,fr⟩ := build 7 (by decide)
  have sz : (frame 7 N).card = 15 := by rw [fr.size];decide +kernel
  have low : 2 ≤ reciprocal (frame 7 N) := by
    have le : 2 ≤ reciprocal (rows 7) := by decide +kernel
    exact le.trans (sum_le_sum_of_subset_of_nonneg
      (show rows 7 ⊆ frame 7 N from fun _ h => mem_insert_of_mem h)
      (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
  have v := propagate fr.irr (by omega) (by omega : (frame 7 N).card ≤ k)
  have mid : (2:ℝ) ≤ (reciprocal (frame 7 N):ℝ) := by exact_mod_cast low
  have hi := Real.log_le_log (show (0:ℝ) < k by exact_mod_cast (show 0 < k by omega))
    (show (k:ℝ) ≤ (2:ℝ)^5*(5/4) by
      have h : (k:ℝ) ≤ 40 := by exact_mod_cast (show k ≤ 40 by omega)
      linarith)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at hi
  norm_num at hi
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4),Real.log_two_lt_d9]

theorem large40 {k : ℕ} (hk : 40 ≤ k) :
    Real.log (k:ℝ) / 2 + (Real.log 2 / 2 - 1/3) < maxReciprocalSum k := by
  obtain ⟨x,hx,len,hi⟩ := chooseSize k hk
  obtain ⟨N,h⟩ := build x (by omega)
  have le : weight 4 ≤ weight x := by
    unfold weight
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  have four : weight 4 = 4 := by decide +kernel
  have v := propagate h.irr (by rw [h.size];omega) (h.size.le.trans len)
  have il := interpolate (by omega) (by omega) hi
  have xp : 0 < (x:ℝ) := Nat.cast_pos.mpr (by omega)
  have pos : (0:ℝ) < 1 / (2*(x:ℝ)) := by positivity
  linarith [improve x N hx]

/-- Every size at which an irreducible family exists. -/
theorem halfLog {k : ℕ} (hk : 5 ≤ k) :
    Real.log (k:ℝ) / 2 < maxReciprocalSum k := by
  by_cases a : k < 15
  · exact small5 hk a
  by_cases b : k < 40
  · exact small15 (by omega) b
  linarith [large40 (k:=k) (by omega),Real.log_two_gt_d9]

theorem uniform (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k:ℝ) / 2 - Real.log 2 ≤ maxReciprocalSum k := by
  by_cases sm : k ≤ 4
  · rw [tiny sm]
    have h := Real.log_le_log (Nat.cast_pos.mpr hk : (0:ℝ) < k)
      (show (k:ℝ) ≤ (2:ℝ)^2 by norm_num;exact_mod_cast sm)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  linarith [halfLog (k:=k) (by omega), Real.log_two_gt_d9]

theorem bestConstant (c : ℝ) :
    (∀ k : ℕ, 1 ≤ k → Real.log (k:ℝ) / 2 - c ≤ maxReciprocalSum k) ↔ Real.log 2 ≤ c := by
  constructor
  · intro h
    have t := h 4 (by decide)
    rw [tiny (by decide),show ((4:ℕ):ℝ) = 2^2 by norm_num,Real.log_pow] at t
    norm_num at t
    linarith
  · intro h k hk
    exact (sub_le_sub_left h _).trans (uniform k hk)

theorem T2 (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k:ℝ) / 2 - 2 ≤ maxReciprocalSum k := by
  linarith [uniform k hk,Real.log_two_lt_d9]

#print axioms large40
#print axioms halfLog
#print axioms uniform
#print axioms bestConstant
#print axioms T2
end Erdos1189
