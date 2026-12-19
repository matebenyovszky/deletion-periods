import OddFamilyCard
import Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}
def dy (j : ℕ) : ℚ := ((2:ℚ)^j)⁻¹
def earlyRows (n : ℕ) (S : Finset ℕ) := S \ late n S

lemma dyPos (j : ℕ) : 0 < dy j := by unfold dy; positivity
lemma dyStep (j : ℕ) : dy (j+1) = dy j / 2 := by
  simp [dy,pow_succ,mul_inv_rev,div_eq_mul_inv,mul_comm]
lemma dyRange (a : ℕ) : ∑ i ∈ range a, dy i = 2 - 2*dy a := by
  induction a with
  | zero => simp [dy]
  | succ a ih => rw [sum_range_succ,ih,dyStep]; ring

/-- Exact reciprocal sum. The first n−1 selected mixed rows contribute
positive weight. Each later selected level replaces a pure binary row. -/
theorem sumIdentity (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a) :
    reciprocal (family n a S) = 1 - dy a +
      (n:ℚ)⁻¹ * (dy a + ∑ i ∈ earlyRows n S, dy i)
      - (1 - (n:ℚ)⁻¹) * ∑ i ∈ late n S, dy i := by
  have ne : a ∉ S := fun h => (lt_irrefl a) (mem_range.mp (sub h))
  have dj : Disjoint ((insert a S).image (fun j => n*2^j))
      ((((range (a+1)).erase 0) \ late n S).image (fun j => 2^j)) := by
    refine disjoint_left.mpr ?_
    intro m hm ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    obtain ⟨i,_,e⟩ := mem_image.mp hm
    exact hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd ⟨_,e.symm⟩)
  have f : Function.Injective (fun j : ℕ => n*2^j) := fun _ _ e =>
    (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (Nat.mul_left_cancel (by omega : 0 < n) e)
  have g : Function.Injective (fun j : ℕ => (2:ℕ)^j) :=
    Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))
  have ls : late n S ⊆ S := filter_subset _ _
  have zm : 0 ∈ range (a+1) := mem_range.mpr (by omega)
  have base : (∑ i ∈ (range (a+1)).erase 0, dy i) = 1 - dy a := by
    have e := sum_erase_add _ dy zm
    rw [dyRange,dyStep,show dy 0 = 1 by simp [dy]] at e
    linarith
  rw [reciprocal,splitFamily,sum_union dj,sum_image f.injOn,sum_image g.injOn]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv,← mul_sum]
  change (n:ℚ)⁻¹ * (∑ i ∈ insert a S, dy i) + (∑ i ∈ (range (a+1)).erase 0 \ late n S, dy i) = _
  rw [sum_insert ne,sum_sdiff_eq_sub (lateSub hn sub),base,earlyRows,sum_sdiff_eq_sub ls]
  ring

#print axioms dyRange
#print axioms sumIdentity
end Deletion.Extremal
