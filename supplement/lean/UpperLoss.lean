import UpperBlocks
import UpperRetained

namespace Erdos1189.Upper
open Finset Deletion Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable def loss (k p : ℕ) := (log (k:ℝ) - log (p:ℝ)) / p

theorem finiteUpper {k : ℕ} (hk : 5 ≤ k) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) {c : ℝ} (hc : 1 ≤ c)
    (big : ∀ p ∈ P, c * (k:ℝ) < (p:ℝ)*p) :
    maxReciprocalSum k + (∑ p ∈ P, loss k p) ≤ 2 + log (k:ℝ) + log (k:ℝ) * (2/c) := by
  obtain ⟨s,a⟩ := attained k hk
  obtain ⟨D,irr,sz,eq⟩ := a.1
  rw [maximum_eq a,← eq,reciprocal_cast]
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have kl : 0 ≤ log (k:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  let N := D.lcm id
  let R := P.filter (fun p => p ∣ N)
  let M := P.filter (fun p => ¬ p ∣ N)
  have sub : R ⊆ (D.lcm id).primeFactors := by
    intro p h
    obtain ⟨mem,dv⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨pr p mem,dv,Digit.nonzero irr.1⟩
  have keep : ∑ p ∈ R, (p:ℝ)⁻¹ ≤ 2/c := by
    apply retained irr.1 irr.minimal sub (by linarith : 0 < c)
    intro p h
    rw [sz]
    exact (big p (mem_filter.mp h).1).le
  have extra : ∑ p ∈ R, loss k p ≤ log (k:ℝ) * (2/c) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left keep kl)
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    have pos := (pr p (mem_filter.mp h).1).one_le
    rw [loss,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (log_nonneg (by exact_mod_cast pos)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have miss := missing (P:=M) irr.1 (show 0 < k by omega)
    (fun p h => pr p (mem_filter.mp h).1) (fun p h => by
      have u := big p (mem_filter.mp h).1
      have t : (k:ℝ) < (p:ℝ)*p := lt_of_le_of_lt (le_mul_of_one_le_left kp.le hc) u
      exact_mod_cast t) (fun p h => (mem_filter.mp h).2)
  change (∑ p ∈ M, loss k p) + _ ≤ _ at miss
  have lg : ∑ i ∈ D.filter (fun i => ¬ i ≤ k), (i:ℝ)⁻¹ ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ D, (k:ℝ)⁻¹ := by
        apply le_trans (b := ∑ _i ∈ D.filter (fun i => ¬ i ≤ k), (k:ℝ)⁻¹)
        · apply sum_le_sum
          intro i hi
          rw [← one_div,← one_div]
          exact one_div_le_one_div_of_le kp (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hi).2))
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => inv_nonneg.mpr kp.le)
      _ = 1 := by rw [sum_const,nsmul_eq_mul,sz,mul_inv_cancel₀ kp.ne']
  have total : (∑ p ∈ R, loss k p) + (∑ p ∈ M, loss k p) = ∑ p ∈ P, loss k p :=
    sum_filter_add_sum_filter_not P (fun p => p ∣ N) (loss k)
  rw [← sum_filter_add_sum_filter_not D (fun i => i ≤ k)]
  linarith only [lg,miss,extra,total,harmonic_le_one_add_log k]
#print axioms finiteUpper
end Erdos1189.Upper
