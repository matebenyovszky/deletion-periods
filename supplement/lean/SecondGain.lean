import SecondProduct

namespace Deletion.Frame
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable def gap (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹
noncomputable def gain (p : ℕ) : ℝ :=
  if p.Prime then eulerMascheroniConstant * log (factor p) - 2*gap p else 0

theorem harmonicGamma {p : ℕ} (hp : 0 < p) :
    log (p:ℝ) + eulerMascheroniConstant - (p:ℝ)⁻¹ ≤ (harmonic p:ℝ) := by
  have g := eulerMascheroniConstant_lt_eulerMascheroniSeq' p
  rw [eulerMascheroniSeq',if_neg hp.ne'] at g
  have eq : _root_.harmonic p = harmonic p + (p:ℚ)⁻¹ := by
    have e : p-1+1 = p := by omega
    simpa only [e,harmonic_eq_sum_Icc,← Finset.Ico_add_one_right_eq_Icc,harmonic]
      using harmonic_succ (p-1)
  rw [eq,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast] at g
  linarith

theorem gapLe {p : ℕ} (hp : 1 < p) : (p:ℝ)⁻¹ / p ≤ gap p := by
  have a : 1 < (p:ℝ) := by exact_mod_cast hp
  have b : 0 < (p:ℝ)-1 := by linarith
  unfold gap
  field_simp
  nlinarith

theorem factorBound {p : ℕ} (hp : 1 < p) : log (factor p) ≤ (p:ℝ)⁻¹ + gap p := by
  have a : 1 < (p:ℝ) := by exact_mod_cast hp
  have b : 0 < (p:ℝ)-1 := by linarith
  have h : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ a)
  apply (log_le_sub_one_of_pos (show 0 < factor p from inv_pos.mpr h)).trans
  unfold gap factor
  exact le_of_eq (by field_simp; ring)

theorem gainBatch (p : ℕ) :
    gain p + (if IsPrimePow p then log (p.minFac:ℝ)/(p:ℝ) else 0) ≤
      ∑ t ∈ batch p, (t:ℝ)⁻¹ := by
  by_cases hp : p.Prime
  · have pp : IsPrimePow p := (isPrimePow_nat_iff _).mpr ⟨p,1,hp,by decide,pow_one p⟩
    have eq := congrArg (fun t : ℚ => (t:ℝ)) (batchReciprocal pp)
    simp only [reciprocal,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_div,Nat.Prime.minFac_eq hp] at eq
    rw [gain,if_pos hp,if_pos pp,Nat.Prime.minFac_eq hp,eq]
    have gp : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
    have gl : eulerMascheroniConstant ≤ 1 := by linarith [eulerMascheroniConstant_lt_two_thirds]
    have bound := mul_le_mul_of_nonneg_left (factorBound hp.one_lt) gp
    have nonneg : 0 ≤ gap p := le_trans (by positivity) (gapLe hp.one_lt)
    have h := div_le_div_of_nonneg_right (harmonicGamma hp.pos) (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    simp only [div_eq_mul_inv] at h ⊢
    have z := gapLe hp.one_lt
    rw [div_eq_mul_inv] at z
    linarith [mul_le_mul_of_nonneg_right gl nonneg]
  · simpa only [gain,if_neg hp,zero_add] using batchLogReal p
#print axioms harmonicGamma
#print axioms gainBatch
end Deletion.Frame

