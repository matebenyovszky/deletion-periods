import BinaryDiscount
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
variable {k r s : ℕ}

theorem Occurs.bounds (h : Occurs k r s) : 5 ≤ r ∧ r ≤ s ∧ s ≤ k+1 := by
  obtain ⟨D,sz,A,E,a,c,b,d,p⟩ := h
  obtain ⟨T,ts,st,f,cov⟩ := p.free
  obtain ⟨V,vs,sv,fixed⟩ := p.fixed
  have lo := atLeastFive (show Good T from fun m hm => d.good _ (ts hm)) cov
  have mid := p.lower V vs c fixed
  have hi := card_le_card vs
  rw [d.card] at hi
  omega

theorem diagonalRange (hk : 9 ≤ k) :
    Occurs k r r ↔ 5 ≤ r ∧ r ≤ k+1 :=
  ⟨fun h => ⟨h.bounds.1,h.bounds.2.2⟩,fun h => partThree k hk r h.1 h.2⟩

theorem freeRange (hk : 9 ≤ k) :
    (∃ t, Occurs k r t) ↔ 5 ≤ r ∧ r ≤ k+1 := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨h.bounds.1,h.bounds.2.1.trans h.bounds.2.2⟩
  · exact fun h => ⟨r,(diagonalRange hk).mpr h⟩

theorem fixedRange (hk : 9 ≤ k) :
    (∃ t, Occurs k t s) ↔ 5 ≤ s ∧ s ≤ k+1 := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨h.bounds.1.trans h.bounds.2.1,h.bounds.2.2⟩
  · exact fun h => ⟨s,(diagonalRange hk).mpr h⟩

#print axioms Occurs.bounds
#print axioms diagonalRange
#print axioms freeRange
#print axioms fixedRange
end Deletion.BinarySizes
