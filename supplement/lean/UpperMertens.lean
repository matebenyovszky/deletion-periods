import UpperFactor

namespace Erdos1189.Upper
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem lowerW (n : ℕ) (hn : 1 ≤ n) : log (n:ℝ) - 3 ≤ W n := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have l := Deletion.Frame.sumLogLower n hn
  rw [factors] at l
  have u : (∑ p ∈ Nat.primesLE n, (n.factorial.factorization p:ℝ) * log (p:ℝ)) ≤
      (n:ℝ) * ∑ p ∈ Nat.primesLE n, log (p:ℝ)/((p:ℝ)-1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    have pr := Nat.prime_of_mem_primesLE h
    have b : (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/((p:ℝ)-1) := by
      have m := Nat.cast_le (α:=ℝ) |>.mpr (Nat.factorization_factorial_le_div_pred pr n)
      have t := m.trans (Nat.cast_div_le (α:=ℝ))
      rw [Nat.cast_sub pr.one_le,Nat.cast_one] at t
      exact t
    refine le_trans (mul_le_mul_of_nonneg_right b (log_nonneg (by exact_mod_cast pr.one_le))) ?_
    exact le_of_eq (by ring)
  have f := gaps n hn
  rw [sum_sub_distrib] at f
  apply (mul_le_mul_iff_right₀ pos).mp
  unfold W
  linarith only [l,u,mul_le_mul_of_nonneg_left f pos.le]

theorem lowerVal {p : ℕ} (pr : p.Prime) (n : ℕ) :
    (n:ℝ)/p ≤ (n.factorial.factorization p:ℝ) + 1 := by
  have pp := pr.pos
  have f : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial pr (show Nat.log p n < Nat.log p n + 2 by omega)]
    have t := single_le_sum (f:=fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
    simpa using t
  apply (div_le_iff₀ (Nat.cast_pos.mpr pp : (0:ℝ) < p)).mpr
  exact_mod_cast (show n ≤ (n.factorial.factorization p + 1)*p by
    have u := Nat.mul_le_mul_right p (Nat.succ_le_succ f)
    apply le_trans _ u
    rw [Nat.succ_mul,mul_comm]
    have := Nat.mod_add_div n p
    have := Nat.mod_lt n pp
    omega)

theorem upperW (n : ℕ) (hn : 1 ≤ n) : W n ≤ log (n:ℝ) + 2 := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have u : (∑ i ∈ range n, log ((i+1:ℕ):ℝ)) ≤ (n:ℝ)*log (n:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range n, log (n:ℝ) := by
        apply sum_le_sum
        intro i hi
        exact log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hi))
      _ = _ := by simp
  rw [factors] at u
  have c := Chebyshev.theta_le_log4_mul_x pos.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at c
  have b : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ ≤ (∑ p ∈ Nat.primesLE n, (n.factorial.factorization p:ℝ) * log (p:ℝ)) +
        ∑ p ∈ Nat.primesLE n, log (p:ℝ) := by
      rw [W,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p h
      have pr := Nat.prime_of_mem_primesLE h
      have v := mul_le_mul_of_nonneg_right (lowerVal pr n)
        (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
      calc
        _ = (n:ℝ)/p * log (p:ℝ) := by ring
        _ ≤ _ := by simpa only [add_mul,one_mul] using v
    _ ≤ _ := by linarith only [u,c,mul_le_mul_of_nonneg_right b pos.le]
#print axioms lowerW
#print axioms lowerVal
#print axioms upperW
end Erdos1189.Upper
