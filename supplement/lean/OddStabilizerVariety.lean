import OddEqualStabilizers
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n a : ℕ} {S : Finset ℕ}

/-- Distinct affine stabilizers as subgroups, retaining both coordinates.
The top residue modulo the penultimate binary level indexes them bijectively. -/
theorem stabilizerVariety (hn : 1 < n) (odd : Odd n) (ha : 0 < a) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    ∃ G : Finset (ℕ → ℤ → Prop), G.card = 2^(a-1) ∧
      ∀ g, g ∈ G ↔ ∃ r, Covers (family n a S) r ∧ g = holdsAt (family n a S) (n*2^a) r := by
  classical
  let B : ℕ := 2^(a-1)
  have bp : 0 < (B:ℤ) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  let N := n*2^a
  obtain ⟨r,cr,_⟩ := minimalFamily hn odd sub many
  let s (i : ℕ) := fun m => r m + ((i:ℤ) - r N)
  have cov (i : ℕ) : Covers (family n a S) (s i) := shiftCover cr _
  have top (i : ℕ) : s i N = (i:ℤ) := by unfold s; omega
  let f (i : ℕ) := holdsAt (family n a S) N (s i)
  refine ⟨(range B).image f,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    have e := (equalStabilizers hn odd ha sub many (cov i) (cov j)).mp eq
    change s i N % (B:ℤ) = s j N % (B:ℤ) at e
    rw [top,top,Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hi),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hj)] at e
    exact_mod_cast e
  intro g
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨s i,cov i,rfl⟩
  rintro ⟨q,cq,rfl⟩
  let i := (q N % (B:ℤ)).toNat
  have rem : (i:ℤ) = q N % (B:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ bp.ne')
  have small := Int.emod_lt_of_pos (q N) bp
  refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
  apply (equalStabilizers hn odd ha sub many (cov i) cq).mpr
  change s i N % (B:ℤ) = q N % (B:ℤ)
  rw [top,rem,Int.emod_emod]

#print axioms stabilizerVariety
end Deletion.Extremal.TwoShapes
