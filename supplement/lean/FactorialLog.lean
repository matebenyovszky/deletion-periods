import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Deletion.Frame
set_option autoImplicit false
open Finset
open scoped ArithmeticFunction.vonMangoldt

/- An elementary factorial estimate and a divisor count. No asymptotic
   estimates for primes or Mertens lemmas are needed. -/

/-- The tangent-line bound on log gives the integral lower estimate for
log(x!) by induction, including the endpoint correction. -/
theorem sumLogLower (x : ℕ) (hx : 1 ≤ x) :
    (x:ℝ) * Real.log (x:ℝ) - (x:ℝ) + 1 ≤
      ∑ i ∈ range x, Real.log ((i+1:ℕ):ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    have xp : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
    have yp : 0 < (x:ℝ)+1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos yp xp)
    rw [Real.log_div yp.ne' xp.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h xp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ xp.ne'] at hh
    rw [sum_range_succ,Nat.cast_succ]
    linarith

/-- Legendre's identity by interchanging the summations over 1 ≤ n ≤ x
and d | n. -/
theorem legendreLog (x : ℕ) :
    (∑ i ∈ range x, Real.log ((i+1:ℕ):ℝ)) =
      ∑ q ∈ range (x+1), ((x/q:ℕ):ℝ) * Λ q := by
  calc
    _ = ∑ i ∈ range x, ∑ q ∈ range (x+1), if q ∣ i+1 then Λ q else 0 := by
      apply sum_congr rfl
      intro i hi
      have ei : (i+1).divisors = (range (x+1)).filter (fun q => q ∣ i+1) := by
        ext q
        rw [Nat.mem_divisors,mem_filter,mem_range]
        constructor
        · rintro ⟨d,_⟩
          have le := Nat.le_of_dvd (Nat.succ_pos i) d
          have := mem_range.mp hi
          exact ⟨by omega,d⟩
        · exact fun h => ⟨h.2,Nat.succ_ne_zero i⟩
      rw [← ArithmeticFunction.vonMangoldt_sum,ei,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]

/-- A lower bound for the weighted prime-power sum with the full endpoint term. -/
theorem logLowerStrong (x : ℕ) (hx : 1 ≤ x) :
    Real.log (x:ℝ) - 1 + 1/(x:ℝ) ≤
      ∑ q ∈ range (x+1), (if IsPrimePow q then Real.log (q.minFac:ℝ) / (q:ℝ) else 0) := by
  have xp : 0 < (x:ℝ) := Nat.cast_pos.mpr hx
  apply (mul_le_mul_iff_right₀ xp).mp
  rw [mul_add,mul_sub,mul_one,mul_div_cancel₀ _ xp.ne',mul_sum]
  refine (sumLogLower x hx).trans ?_
  rw [legendreLog]
  apply sum_le_sum
  intro q _
  calc
    _ ≤ ((x:ℝ)/(q:ℝ)) * Λ q :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [ArithmeticFunction.vonMangoldt_apply]
      split <;> ring

theorem logLower (x : ℕ) (hx : 1 ≤ x) :
    Real.log (x:ℝ) - 1 ≤
      ∑ q ∈ range (x+1), (if IsPrimePow q then Real.log (q.minFac:ℝ) / (q:ℝ) else 0) :=
  (le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg x))).trans
    (logLowerStrong x hx)

#print axioms logLowerStrong
#print axioms logLower
end Deletion.Frame
