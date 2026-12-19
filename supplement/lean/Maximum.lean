import Five
import Mathlib.Order.WellQuasiOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Deletion
set_option autoImplicit false

/-- Attainment by the well-quasi-order on k-tuples, with no bound on
the period and no appeal to a classification of irreducible systems. -/
theorem attained (k : ℕ) (hk : 5 ≤ k) : ∃ s : ℚ, Maximum k s := by
  classical
  let X := {D : Finset ℕ // IRR D ∧ D.card = k}
  let v (D : X) := reciprocal D.val
  obtain ⟨U,hu⟩ := allSizes k hk
  by_contra no
  have move (d : X) : ∃ e : X, v d < v e := by
    by_contra bad
    apply no
    refine ⟨v d,⟨d.val,d.property.1,d.property.2,rfl⟩,?_⟩
    intro V irr len
    exact le_of_not_gt (fun h => bad ⟨⟨V,irr,len⟩,h⟩)
  let f : ℕ → X := Nat.rec (motive:=fun _ => X) ⟨U,hu⟩ (fun _ d => (move d).choose)
  have strictSeq : StrictMono (fun i => v (f i)) :=
    strictMono_nat_of_lt_succ (fun i => (move (f i)).choose_spec)
  let label (d : X) : Fin k ≃ d.val :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,d.property.2])
  let a (d : X) (j : Fin k) := (label d j).val
  have pos (d : X) (j : Fin k) : 0 < (a d j : ℚ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_of_lt (d.property.1.1 _ (label d j).property))
  have sum (d : X) : v d = ∑ j : Fin k, (a d j : ℚ)⁻¹ := by
    unfold v reciprocal
    rw [← Finset.sum_coe_sort d.val (fun n : ℕ => (n:ℚ)⁻¹)]
    exact ((label d).sum_comp (fun j : d.val => (j.val:ℚ)⁻¹)).symm
  obtain ⟨i,j,lt,le⟩ := wellQuasiOrdered_le (fun n => a (f n))
  have h : v (f j) ≤ v (f i) := by
    rw [sum,sum]
    exact Finset.sum_le_sum (fun r _ => (inv_le_inv₀ (pos (f j) r) (pos (f i) r)).mpr
      (Nat.cast_le.mpr (le r)))
  exact (not_le_of_gt (strictSeq lt)) h

theorem proposition23 (k : ℕ) (hk : 5 ≤ k) :
    ∃ s t : ℚ, Maximum k s ∧ Maximum (k+1) t ∧ s < t := by
  obtain ⟨s,a⟩ := attained k hk
  obtain ⟨t,b⟩ := attained (k+1) (by omega)
  exact ⟨s,t,a,b,strict a b⟩

#print axioms attained
#print axioms proposition23
end Deletion
