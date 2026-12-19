import Triangular
namespace Deletion.Frame
open Finset
set_option autoImplicit false

theorem costUnbounded (k : ℕ) : ∃ t, k ≤ weight t := by
  obtain ⟨p,le,hp⟩ := Nat.exists_infinite_primes (k+1)
  have pp : IsPrimePow p := (isPrimePow_nat_iff _).mpr ⟨p,1,hp,by decide,pow_one p⟩
  refine ⟨p,?_⟩
  unfold weight
  apply le_trans _ (single_le_sum (f := fun q : ℕ => if IsPrimePow q then q.minFac-1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self p)))
  rw [if_pos pp,hp.minFac_eq]
  omega

theorem lastAffordable (k : ℕ) (hk : 5 ≤ k) :
    ∃ x : ℕ, 4 ≤ x ∧ 1 + weight x ≤ k ∧ k ≤ weight (x+1) ∧ k ≤ x^2 := by
  let t := Nat.find (costUnbounded k)
  have hit : k ≤ weight t := Nat.find_spec (costUnbounded k)
  have large : 5 ≤ t := by
    by_contra! h
    have le : weight t ≤ weight 4 := by
      unfold weight
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    have four : weight 4 = 4 := by decide +kernel
    omega
  have before : ¬ k ≤ weight (t-1) := Nat.find_min (costUnbounded k) (show t-1 < t by omega)
  refine ⟨t-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)],?_⟩
  have tri := triangular t
  have high : t ≤ 2*(t-1) := by omega
  nlinarith [Nat.mul_le_mul_right (t-1) high]

#print axioms costUnbounded
#print axioms lastAffordable
end Deletion.Frame

