import UpperGrid
import UpperBands

namespace Erdos1189.Upper
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable def selected (n : ℕ) (x : ℝ) := (grid n).biUnion (band x)

theorem disjointBands {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Set.PairwiseDisjoint (↑(grid n) : Set ℕ) (band x) := by
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  intro p h k
  obtain ⟨_,l,r⟩ := bandMem.mp h
  obtain ⟨_,s,t⟩ := bandMem.mp k
  rcases ne.lt_or_gt with a|a
  · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from a)
    exact (not_le_of_gt s) (r.trans (mul_le_mul_of_nonneg_right le hx))
  · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from a)
    exact (not_le_of_gt l) (t.trans (mul_le_mul_of_nonneg_right le hx))

theorem selectedLarge {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    {x : ℝ} (hx : 0 ≤ x) (size : 2*(n:ℝ)*x = log (k:ℝ))
    (cutoff : log (n:ℝ) ≤ 2*x) {p : ℕ} (h : p ∈ selected n x) :
    p.Prime ∧ (n:ℝ)*k < (p:ℝ)*p := by
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp h
  obtain ⟨pr,l,_⟩ := bandMem.mp mem
  have le : (n:ℝ)+1 ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨pr,lt_of_not_ge ?_⟩
  intro bad
  have comp := log_le_log (mul_pos pp pp) bad
  rw [log_mul pp.ne' pp.ne',log_mul np.ne' kp.ne'] at comp
  linarith only [comp,cutoff,l,size,mul_le_mul_of_nonneg_right le hx]

theorem bandLoss {n k i : ℕ} (hi : i ∈ grid n) {x : ℝ} (hx : 0 ≤ x)
    (size : 2*(n:ℝ)*x = log (k:ℝ)) :
    slope n i * (x-6) ≤ ∑ p ∈ band x i, loss k p := by
  refine le_trans (mul_le_mul_of_nonneg_left (bandW hx i) (limits hi).1) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨pr,_,le⟩ := bandMem.mp hp
  have ip : 0 < (i:ℝ)+1 := by positivity
  have c := mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(n:ℝ)/((i:ℝ)+1) by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ ip.ne',size] at c
  rw [loss,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold slope
  linarith

theorem totalLoss {n k : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (size : 2*(n:ℝ)*x = log (k:ℝ)) :
    (2*(n:ℝ)*log 2-n-4)*x - 6*n ≤ ∑ p ∈ selected n x, loss k p := by
  rw [selected,sum_biUnion (disjointBands hx n)]
  refine le_trans ?_ (sum_le_sum (fun i h => bandLoss h hx size))
  rw [← sum_mul]
  obtain ⟨l,u⟩ := gridSlope hn
  linarith only [mul_le_mul_of_nonneg_right l hx,u]
#print axioms disjointBands
#print axioms selectedLarge
#print axioms bandLoss
#print axioms totalLoss
end Erdos1189.Upper
