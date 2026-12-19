import FactorialLog
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Erdos1189.Upper
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable def potential (n : ℕ) := (log (n:ℝ) + 2) / (n:ℝ)

theorem gap {p : ℕ} (h : 2 ≤ p) :
    log (p:ℝ) / ((p:ℝ)-1) - log (p:ℝ) / p ≤ potential (p-1) - potential p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have pos : (0:ℝ) < p := by linarith
  have pred : (0:ℝ) < p-1 := by linarith
  have est := log_le_sub_one_of_pos (div_pos pos pred)
  rw [log_div pos.ne' pred.ne',div_sub_one pred.ne'] at est
  have t := (le_div_iff₀ pred).mp est
  have u := mul_le_mul_of_nonneg_right t pos.le
  have v : (log (p:ℝ) - log ((p:ℝ)-1)) * p ≤ 2 := by
    apply (mul_le_mul_iff_left₀ pred).mp
    linarith
  unfold potential
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  field_simp
  linarith

noncomputable def W (n : ℕ) := ∑ p ∈ Nat.primesLE n, log (p:ℝ) / p

theorem gaps (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (log (p:ℝ) / ((p:ℝ)-1) - log (p:ℝ) / p) ≤ 2 := by
  have sub : Nat.primesLE n ⊆ Icc 2 n :=
    fun p h => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).two_le,Nat.le_of_mem_primesLE h⟩
  have nn (p : ℕ) (h : p ∈ Icc 2 n) :
      0 ≤ log (p:ℝ) / ((p:ℝ)-1) - log (p:ℝ) / p := by
    have pp : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp h).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by linarith))
      (by linarith) (by linarith))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p h _ => nn p h)).trans ?_
  refine (sum_le_sum (fun p h => gap (mem_Icc.mp h).1)).trans ?_
  have eq : ∑ p ∈ Icc 2 n, (potential (p-1) - potential p) = potential 1 - potential n := by
    clear sub nn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega : 2 ≤ n+1),ih,Nat.add_sub_cancel]
      ring
  rw [eq]
  have pos : 0 ≤ potential n := div_nonneg
    (add_nonneg (log_nonneg (by exact_mod_cast hn)) (by norm_num)) (Nat.cast_nonneg _)
  have one : potential 1 = 2 := by simp [potential]
  linarith

theorem factors (n : ℕ) :
    (∑ i ∈ range n, log ((i+1:ℕ):ℝ)) =
    ∑ p ∈ Nat.primesLE n, ((n.factorial.factorization p:ℕ):ℝ) * log (p:ℝ) := by
  have e : (n.factorial).primeFactors = Nat.primesLE n := by
    ext p
    constructor
    · intro h
      obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp h
      simp [Nat.mem_primesLE,pr,pr.dvd_factorial.mp dvd]
    · intro h
      have pr := Nat.prime_of_mem_primesLE h
      exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_factorial.mpr (Nat.le_of_mem_primesLE h),Nat.factorial_ne_zero _⟩
  have lhs : ∑ i ∈ range n, log ((i+1:ℕ):ℝ) = log (n.factorial:ℝ) := by
    clear e
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,log_mul
        (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),add_comm]
  have prod : (∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p) = n.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  rw [e] at prod
  rw [lhs]
  conv_lhs => rw [← prod,Nat.cast_prod]
  rw [log_prod]
  · simp only [Nat.cast_pow,log_pow]
  · intro p h
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE h).ne_zero)
#print axioms gap
#print axioms gaps
#print axioms factors
end Erdos1189.Upper
