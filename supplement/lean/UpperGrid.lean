import UpperLoss

namespace Erdos1189.Upper
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

def grid (n : ℕ) := Ico (n+1) (2*n)
noncomputable def slope (n i : ℕ) : ℝ := (2*(n:ℝ)) / ((i:ℝ)+1) - 1

theorem limits {n i : ℕ} (h : i ∈ grid n) : 0 ≤ slope n i ∧ slope n i ≤ 1 := by
  obtain ⟨l,r⟩ := mem_Ico.mp h
  have a : (n:ℝ)+1 ≤ i := by exact_mod_cast l
  have b : (i:ℝ)+1 ≤ 2*(n:ℝ) := by exact_mod_cast (show i+1 ≤ 2*n by omega)
  have p : 0 < (i:ℝ)+1 := by positivity
  unfold slope
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ p).mpr (by linarith)),
    sub_le_iff_le_add.mpr ((div_le_iff₀ p).mpr (by linarith))⟩

theorem logStep (i : ℕ) : log (((i+1:ℕ):ℝ)+1) - log ((i:ℝ)+1) ≤ 1/((i:ℝ)+1) := by
  have p : 0 < (i:ℝ)+1 := by positivity
  have q : 0 < ((i+1:ℕ):ℝ)+1 := by positivity
  have t := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne',div_sub_one p.ne',Nat.cast_succ,add_sub_cancel_left] at t
  simpa only [Nat.cast_succ] using t

theorem gridLog {n : ℕ} (hn : 1 ≤ n) :
    log 2 - 2/(n:ℝ) ≤ ∑ i ∈ grid n, (1:ℝ)/((i:ℝ)+1) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans ?_ (sum_le_sum (fun i (_ : i ∈ grid n) => logStep i))
  unfold grid
  rw [sum_Ico_sub (fun i : ℕ => log ((i:ℝ)+1)) (by omega : n+1 ≤ 2*n)]
  push_cast
  have hi := log_le_log (by positivity : 0 < 2*(n:ℝ)) (by linarith : 2*(n:ℝ) ≤ 2*n+1)
  rw [log_mul (by norm_num) np.ne'] at hi
  have p : 0 < (n:ℝ)+1+1 := by positivity
  have t := log_le_sub_one_of_pos (div_pos p np)
  rw [log_div p.ne' np.ne',div_sub_one np.ne',show (n:ℝ)+1+1-n = 2 by ring] at t
  linarith

theorem gridSlope {n : ℕ} (hn : 1 ≤ n) :
    2*(n:ℝ)*log 2 - n - 4 ≤ ∑ i ∈ grid n, slope n i ∧
    ∑ i ∈ grid n, slope n i ≤ (n:ℝ) := by
  have sz : (grid n).card ≤ n := by rw [grid,Nat.card_Ico];omega
  have one : (∑ _i ∈ grid n, (1:ℝ)) ≤ n := by simpa using (Nat.cast_le.mpr sz : ((grid n).card:ℝ) ≤ n)
  refine ⟨?_,(sum_le_sum (fun i h => (limits h).2)).trans one⟩
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have est := mul_le_mul_of_nonneg_left (gridLog hn) (by positivity : 0 ≤ 2*(n:ℝ))
  have eq : ∑ i ∈ grid n, slope n i =
      (2*(n:ℝ)) * (∑ i ∈ grid n, (1:ℝ)/((i:ℝ)+1)) - (∑ _i ∈ grid n, (1:ℝ)) := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold slope
    ring
  rw [eq]
  rw [mul_sub,show 2*(n:ℝ)*(2/n)=4 by field_simp;ring] at est
  linarith
#print axioms limits
#print axioms gridLog
#print axioms gridSlope
end Erdos1189.Upper
