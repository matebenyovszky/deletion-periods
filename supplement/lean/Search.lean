import Normalize
import Transfer
namespace Deletion
set_option autoImplicit false
open Residues

theorem shiftCover {D : Finset ℕ} {a : ℕ → ℤ} (cov : Covers D a) (t : ℤ) :
    Covers D (fun m => a m + t) := by
  intro x
  obtain ⟨m,hm,hit⟩ := cov (x-t)
  refine ⟨m,hm,?_⟩
  have eq := Int.ModEq.add_right t hit
  rw [sub_add_cancel] at eq
  exact eq

theorem shiftMinimal {D : Finset ℕ} {a : ℕ → ℤ} (mi : Minimal D a) (t : ℤ) :
    Minimal D (fun m => a m + t) := by
  refine ⟨shiftCover mi.1 t,?_⟩
  intro m hm
  obtain ⟨x,hx,only⟩ := mi.2 m hm
  exact ⟨x+t,Int.ModEq.add_right t hx,fun l hl hit =>
    only l hl (Int.ModEq.add_right_cancel' t hit)⟩

/-- An arbitrary list of positive moduli, initialized at period 1.
    Both assignments use a single common translation within their own search.
    In the application to a deletion the second search has its own list. -/
theorem restrictSearch (ms : List ℕ) (pos : ∀ m ∈ ms, 0 < m) :
    ((∃ a, Covers ms.toFinset a) ↔
      ∃ a, Canonical 1 a ms ∧ Covers ms.toFinset a) ∧
    ((∃ a, Minimal ms.toFinset a) ↔
      ∃ a, Canonical 1 a ms ∧ Minimal ms.toFinset a) := by
  constructor
  · constructor
    · rintro ⟨a,c⟩
      obtain ⟨t,can,_⟩ := normalizeAll ms pos a 1
      exact ⟨_,can,shiftCover c t⟩
    · rintro ⟨a,_,c⟩
      exact ⟨a,c⟩
  · constructor
    · rintro ⟨a,c⟩
      obtain ⟨t,can,_⟩ := normalizeAll ms pos a 1
      exact ⟨_,can,shiftMinimal c t⟩
    · rintro ⟨a,_,c⟩
      exact ⟨a,c⟩

#print axioms restrictSearch
end Deletion
