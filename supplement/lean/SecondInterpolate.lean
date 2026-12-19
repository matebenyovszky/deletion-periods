import SecondCost
import SecondPick
namespace Deletion.Frame
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem interpolateLog {k x : ℕ} (hk : 5 ≤ k) (hx : 4 ≤ x)
    (hi : k ≤ weight (x+1)) (sq : k ≤ x^2) :
    log (k:ℝ) / 2 + (1/2:ℝ) * log (log (k:ℝ)) - log 144 / 2 ≤ log (x:ℝ) ∧
    log (log (k:ℝ)) - log 2 ≤ log (log (x:ℝ)) := by
  have kp : 1 < (k:ℝ) := by exact_mod_cast show 1 < k by omega
  have xp : 1 < (x:ℝ) := by exact_mod_cast show 1 < x by omega
  have h := log_le_log (by linarith : 0 < (k:ℝ)) (show (k:ℝ) ≤ (x:ℝ)^2 by exact_mod_cast sq)
  rw [log_pow] at h
  norm_num at h
  have z := log_le_log (log_pos kp) h
  rw [log_mul (by norm_num) (log_pos xp).ne'] at z
  refine ⟨?_,by linarith⟩
  have up : log (k:ℝ) ≤ 2 * log ((↑(x+1:ℕ)):ℝ) := by
    push_cast
    linarith [log_le_log (show 0 < (x:ℝ) by linarith) (show (x:ℝ) ≤ x+1 by linarith)]
  have l : (k:ℝ)*log (k:ℝ) ≤ 144*(x:ℝ)^2 := by
    calc
      _ ≤ (weight (x+1):ℝ) * (2 * log ((↑(x+1:ℕ)):ℝ)) :=
        mul_le_mul (by exact_mod_cast hi) up (log_pos kp).le (by positivity)
      _ ≤ 2 * (18 * (↑(x+1:ℕ):ℝ)^2) := by linarith [costBound (x+1)]
      _ ≤ _ := by push_cast; nlinarith
  have le := log_le_log (mul_pos (show 0 < (k:ℝ) by linarith) (log_pos kp)) l
  rw [log_mul (by positivity) (log_pos kp).ne',log_mul (by norm_num) (by positivity),
    log_pow] at le
  norm_num at le
  linarith
#print axioms interpolateLog
end Deletion.Frame

