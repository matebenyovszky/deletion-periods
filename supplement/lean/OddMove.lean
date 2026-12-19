import OddLabels
import Mathlib.Data.Fintype.Perm
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {a n i : ℕ} {S : Finset ℕ} {r : ℕ → ℤ}

def mark (hn : 1 < n) (x : ℤ) : Fin n := ⟨tag n x,tagLT hn x⟩

lemma eqMark (hn : 1 < n) (x y : ℤ) :
    x ≡ y [ZMOD (n:ℤ)] ↔ mark hn x = mark hn y := by
  constructor
  · intro h
    exact Fin.ext (congrArg Int.toNat h)
  · intro e
    have t : tag n x = tag n y := congrArg Fin.val e
    exact ((tagIff hn (tagLT hn y)).mp t).trans ((tagIff hn (tagLT hn y)).mp rfl).symm

lemma move (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a) (u : Equiv.Perm (Fin n)) (t : ℤ) :
    ∃ f : ℤ → ℤ, (∀ x, mark hn (f x) = u (mark hn x)) ∧
      (∀ x, Same a (f x) (x+t)) ∧
      ∀ m ∈ family n a S, ∀ x y, f x ≡ f y [ZMOD (m:ℤ)] ↔ x ≡ y [ZMOD (m:ℤ)] := by
  let d := ((2^a:ℕ):ℤ)
  have dp : 0 < d := Int.natCast_pos.mpr (Nat.two_pow_pos a)
  choose f lab bin using (fun x : ℤ => crt odd (u (mark hn x)).val a ((x+t)%d).toNat)
  have markF (x : ℤ) : mark hn (f x) = u (mark hn x) :=
    Fin.ext ((tagIff hn (u (mark hn x)).isLt).mpr (lab x))
  have eq (x : ℤ) : Same a (f x) (x+t) := by
    have h := bin x
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ dp.ne')] at h
    exact h.trans (show (x+t)%d ≡ x+t [ZMOD d] from Int.emod_emod _ _)
  have low (j : ℕ) (le : j ≤ a) (x y : ℤ) :
      f x ≡ f y [ZMOD ((2^j:ℕ):ℤ)] ↔ x ≡ y [ZMOD ((2^j:ℕ):ℤ)] := by
    have b (z : ℤ) := Int.ModEq.of_dvd
      (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le)) (eq z)
    exact ⟨fun h => Int.ModEq.add_right_cancel' t ((b x).symm.trans (h.trans (b y))),
      fun h => (b x).trans ((Int.ModEq.add_right t h).trans (b y).symm)⟩
  refine ⟨f,markF,eq,?_⟩
  intro m hm x y
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have le : j ≤ a := by
      rcases mem_insert.mp hj with e|h
      · exact e.le
      exact (mem_range.mp (sub h)).le
    have co : (n:ℤ).natAbs.Coprime ((2^j:ℕ):ℤ).natAbs := by
      simpa using (Nat.coprime_two_right.mpr odd).pow_right j
    rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul co,
      ← Int.modEq_and_modEq_iff_modEq_mul co,low j le,eqMark hn,eqMark hn,markF,markF,
      u.apply_eq_iff_eq]
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact low _ (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) x y

#print axioms move
end Deletion.Extremal.TwoShapes
