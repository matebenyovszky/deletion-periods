import UpperSelection

/- A self-contained proof of the upper constant from Öztürk, Theorem 1.4.
   The parameter n controls an elementary lower sum for log 2. -/
namespace Erdos1189
open Finset Filter Real Upper
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem upperEffective {n k : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (cut : (n:ℝ)*log (n:ℝ) ≤ log (k:ℝ)) :
    maxReciprocalSum k ≤ (3/2 - log 2 + 4/(n:ℝ))*log (k:ℝ) + 6*n + 2 := by
  let x := log (k:ℝ)/(2*n)
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have l := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  have hx : 0 ≤ x := div_nonneg l (by positivity)
  have size : 2*(n:ℝ)*x = log (k:ℝ) := mul_div_cancel₀ _ (by positivity)
  have a : log (n:ℝ) ≤ 2*x := by
    apply (mul_le_mul_iff_right₀ np).mp
    linarith only [cut,size]
  have h (p : ℕ) (hp : p ∈ selected n x) :=
    selectedLarge hn (show 0 < k by omega) hx size a hp
  have f := finiteUpper (P:=selected n x) hk (fun p hp => (h p hp).1) n1 (fun p hp => (h p hp).2)
  have cost := totalLoss hn hx size
  have ex (b : ℝ) : log (k:ℝ) * (b/(n:ℝ)) = 2*x*b := by
    rw [← size]
    field_simp
  have corr : 4/(n:ℝ)*log (k:ℝ) = 2*x*4 := by rw [mul_comm];exact ex 4
  rw [ex 2] at f
  rw [add_mul,corr]
  linarith only [cost,f,size,congrArg (fun z : ℝ => z*log 2) size]

theorem upperCutoff {n k : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (cut : (n:ℝ)*(6*n+2) ≤ log (k:ℝ)) :
    ratio k ≤ 3/2 - log 2 + 5/(n:ℝ) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have pos := log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have c := mul_le_mul_of_nonneg_left
    (show log (n:ℝ) ≤ 6*n+2 by linarith [log_le_sub_one_of_pos np]) np.le
  have extra : 6*(n:ℝ)+2 ≤ (1/(n:ℝ))*log (k:ℝ) := by
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ np).mpr (by linarith)
  apply (div_le_iff₀ pos).mpr
  have est := upperEffective hn hk (c.trans cut)
  simp only [div_eq_mul_inv] at est extra ⊢
  linarith only [est,extra]

theorem upperEventually {b : ℝ} (hb : 3/2 - log 2 < b) :
    ∀ᶠ k : ℕ in atTop, ratio k ≤ b := by
  have d := sub_pos.mpr hb
  obtain ⟨n,hn⟩ := exists_nat_gt (5/(b-(3/2-log 2)))
  have np : (0:ℝ) < n := lt_trans (by positivity) hn
  have ns : 1 ≤ n := Nat.cast_pos.mp np
  have small : 5/(n:ℝ) < b-(3/2-log 2) :=
    (div_lt_iff₀ np).mpr (by linarith [(div_lt_iff₀ d).mp hn])
  obtain ⟨N,hN⟩ := exists_nat_gt (exp ((n:ℝ)*(6*n+2)))
  filter_upwards [eventually_ge_atTop 5,eventually_ge_atTop N] with k hk hkn
  have cut := log_le_log (exp_pos _) (hN.le.trans (Nat.cast_le.mpr hkn))
  rw [log_exp] at cut
  exact (upperCutoff ns hk cut).trans (by linarith)

theorem upperLimit : limsup ratio atTop ≤ 3/2 - log 2 := by
  have lo : ∀ᶠ k in atTop, (1:ℝ)/2 ≤ ratio k := by
    filter_upwards [eventually_ge_atTop 5] with k hk
    have pos := log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
    exact (le_div_iff₀ pos).mpr (by linarith [halfLog hk])
  by_contra! h
  obtain ⟨b,hb,lt⟩ := exists_between h
  exact (not_le_of_gt lt) (limsup_le_of_le
    (isBoundedUnder_of_eventually_ge lo).isCoboundedUnder_flip (upperEventually hb))

#print axioms upperEffective
#print axioms upperCutoff
#print axioms upperEventually
#print axioms upperLimit
end Erdos1189
