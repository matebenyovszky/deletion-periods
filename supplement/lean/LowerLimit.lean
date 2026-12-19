import HalfLog
import Mathlib.Order.LiminfLimsup

namespace Erdos1189
open Filter Finset Deletion
set_option autoImplicit false

theorem upperAux {k : ℕ} (hk : 5 ≤ k) :
    maxReciprocalSum k ≤ 2 + Real.log k := by
  obtain ⟨s,a⟩ := attained k hk
  obtain ⟨D,irr,sz,eq⟩ := a.1
  rw [maximum_eq a,← eq,reciprocal_cast]
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  let f (i : ℕ) := (i:ℝ)⁻¹
  have sm : ∑ i ∈ D.filter (fun i => i ≤ k), f i ≤ (harmonic k:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨mem,le⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨(irr.1 _ mem).le,le⟩
    · exact fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have lg : ∑ i ∈ D.filter (fun i => ¬ i ≤ k), f i ≤ 1 := by
    calc
      _ ≤ ∑ _i ∈ D, (k:ℝ)⁻¹ := by
        apply le_trans (b := ∑ _i ∈ D.filter (fun i => ¬ i ≤ k), (k:ℝ)⁻¹)
        · apply sum_le_sum
          intro i hi
          unfold f
          rw [← one_div,← one_div]
          exact one_div_le_one_div_of_le kp (Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hi).2))
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => inv_nonneg.mpr kp.le)
      _ = 1 := by rw [sum_const,nsmul_eq_mul,sz,mul_inv_cancel₀ kp.ne']
  change ∑ i ∈ D, f i ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun i => i ≤ k)]
  linarith [harmonic_le_one_add_log k]

noncomputable def ratio (k : ℕ) := maxReciprocalSum k / Real.log k

theorem lowerLimit :
    (1:ℝ)/2 ≤ liminf ratio atTop ∧ liminf ratio atTop ≤ limsup ratio atTop := by
  have lo : ∀ᶠ k in atTop, (1:ℝ)/2 ≤ ratio k := by
    filter_upwards [eventually_ge_atTop 5] with k hk
    have pos := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
    exact (le_div_iff₀ pos).mpr (by linarith [halfLog hk])
  have hi : ∀ᶠ k in atTop, ratio k ≤ 5 := by
    filter_upwards [eventually_ge_atTop 5] with k hk
    have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ k by exact_mod_cast (show 2 ≤ k by omega))
    have pos : 0 < Real.log k := by linarith [Real.log_two_gt_d9]
    exact (div_le_iff₀ pos).mpr (by linarith [upperAux hk,Real.log_two_gt_d9])
  have up := isBoundedUnder_of_eventually_le hi
  exact ⟨le_liminf_of_le up.isCoboundedUnder_flip lo,
    liminf_le_limsup up (isBoundedUnder_of_eventually_ge lo)⟩

#print axioms upperAux
#print axioms lowerLimit
end Erdos1189
