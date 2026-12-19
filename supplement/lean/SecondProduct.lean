import FrameLog
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Deletion.Frame
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable def factor (p : ℕ) : ℝ := (1 - (p:ℝ)⁻¹)⁻¹

theorem finiteProduct (x : ℕ) (hx : 2 ≤ x) :
    log (log (x:ℝ)) ≤ ∑ p ∈ (x+1).primesBelow, log (factor p) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have small {p : ℕ} (h : Nat.Prime p) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have series := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) small (x+1)).2
  have sm (i : ℕ) (hi : i ∈ Ico 1 x) : i ∈ (x+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans (Nat.lt_succ_self _))
  let s := (Ico 1 x).attach.image (fun i => (⟨i.val,sm _ i.property⟩ : (x+1).smoothNumbers))
  have lower : log (x:ℝ) ≤ ∏ p ∈ (x+1).primesBelow, factor p := by
    apply (harmonicLower x (by omega)).trans
    have le := sum_le_hasSum s (fun i _ => show 0 ≤ (i.val:ℝ)⁻¹ from by positivity) series
    apply le_trans _ le
    unfold harmonic s
    rw [Rat.cast_sum,sum_image]
    · simp only [Rat.cast_inv,Rat.cast_natCast]
      exact le_of_eq (Finset.sum_attach (Ico 1 x) (fun n => (n:ℝ)⁻¹)).symm
    · intro i _ j _ eq
      exact Subtype.ext (congrArg (fun y : (x+1).smoothNumbers => y.val) eq)
  have nonzero (p : ℕ) (hp : p ∈ (x+1).primesBelow) : factor p ≠ 0 := by
    exact inv_ne_zero (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (show 1 < (p:ℝ) by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt))).ne'
  rw [← Real.log_prod nonzero]
  exact log_le_log (log_pos (by exact_mod_cast show 1 < x by omega)) lower

#print axioms finiteProduct
end Deletion.Frame

