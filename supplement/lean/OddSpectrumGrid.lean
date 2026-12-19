import OddSumUniqueEndpoints
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {a i : ℕ} {S : Finset ℕ}

/-- Twice the unit of the inverse period is the grid spacing. -/
def gridPoint (a : ℕ) (D : Finset ℕ) : ℚ :=
  1 + 3*(2:ℚ)^a*(reciprocal D-1)/2

def gridIndex (a : ℕ) (S : Finset ℕ) : ℤ :=
  (∑ i ∈ earlyRows 3 S, (2:ℤ)^(a-1-i)) - ∑ i ∈ late 3 S, (2:ℤ)^(a-i)

lemma dyScale {i a : ℕ} (h : i ≤ a) : (2:ℚ)^a * dy i = 2^(a-i) := by
  calc
    _ = (2:ℚ)^(a-i) * 2^i * dy i := by rw [← pow_add,Nat.sub_add_cancel h]
    _ = _ := by rw [dy,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem gridIdentity (sub : S ⊆ range a) :
    gridPoint a (family 3 a S) = (gridIndex a S : ℚ) := by
  have pos : (2:ℚ)^a * dy a = 1 := by rw [dyScale (le_refl a),Nat.sub_self,pow_zero]
  have early : (∑ i ∈ earlyRows 3 S, (2:ℚ)^(a-1-i)) =
      (2:ℚ)^a * (∑ i ∈ earlyRows 3 S, dy i) / 2 := by
    rw [mul_sum,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    have lt := mem_range.mp (sub (mem_sdiff.mp hi).1)
    rw [dyScale lt.le,show a-i = a-1-i+1 by omega,pow_succ]
    ring
  have tail : (∑ i ∈ late 3 S, (2:ℚ)^(a-i)) =
      (2:ℚ)^a * (∑ i ∈ late 3 S, dy i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => (dyScale (mem_range.mp (sub (mem_filter.mp hi).1)).le).symm)
  rw [gridPoint,gridIndex,sumIdentity (by decide : 1 < 3) (by decide : Odd 3) sub]
  push_cast
  rw [early,tail]
  linarith only [pos]

theorem maximalGrid (k : ℕ) (hk : 5 ≤ k) (D : Finset ℕ)
    (irr : Erdos1189.IsIrreducibleCoveringSet D) (sz : D.card = k)
    (mem : 3*2^(k-3) ∈ D) :
    ∃ b : ℤ, gridPoint (k-3) D = b := by
  have cand : D ∈ candidates 3 (k-3) := by
    rw [classification Nat.prime_three (by decide : Odd 3)]
    exact ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,mem⟩
  obtain ⟨T,ht,rfl⟩ := mem_image.mp cand
  exact ⟨_,gridIdentity (mem_powerset.mp (mem_filter.mp ht).1)⟩

#print axioms dyScale
#print axioms gridIdentity
#print axioms maximalGrid
end Deletion.Extremal
