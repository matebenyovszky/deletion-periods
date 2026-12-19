import SecondOrder
import LowerLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos1189
open Filter Real
set_option autoImplicit false

/-- An explicit cutoff. The normalized surplus is eventually bounded below
by every real number less than γ + 1/2. No boundedness of the surplus is assumed. -/
theorem surplusCutoff {ε : ℝ} (pos : 0 < ε) {k : ℕ} (size : 5 ≤ k)
    (cut : exp (exp (6/ε)) ≤ (k:ℝ)) :
    eulerMascheroniConstant + 1/2 - ε ≤
      (maxReciprocalSum k - log (k:ℝ)/2) / log (log (k:ℝ)) := by
  have a := log_le_log (exp_pos _) cut
  rw [log_exp] at a
  have b := log_le_log (exp_pos _) a
  rw [log_exp] at b
  have lp : 0 < log (log (k:ℝ)) := lt_of_lt_of_le (by positivity) b
  apply (le_div_iff₀ lp).mpr
  linarith [secondOrder size,(div_le_iff₀ pos).mp b]

theorem surplusEventually {c : ℝ} (hc : c < eulerMascheroniConstant + 1/2) :
    ∀ᶠ k : ℕ in atTop,
      c ≤ (maxReciprocalSum k - log (k:ℝ)/2) / log (log (k:ℝ)) := by
  let ε := eulerMascheroniConstant + 1/2 - c
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp (6/ε)))
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop N] with k hk hkn
  have cut : exp (exp (6/ε)) ≤ (k:ℝ) := hN.le.trans (Nat.cast_le.mpr hkn)
  have h := surplusCutoff (sub_pos.mpr hc) hk cut
  rwa [sub_sub_cancel] at h

#print axioms surplusCutoff
#print axioms surplusEventually
end Erdos1189

