import EightRows
import EightBranches
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {D : Finset ℕ} {a c : ℕ → ℤ} {A E b r s : ℕ}

/-- A displayed minimum of nine would make the whole output minimal.
Through nine rows this forces irreducibility even with fresh residues. -/
theorem Display.belowNine (d : Display D A E a c b) (sz : D.card = 8)
    (p : Sizes (output D A E) c r s) (lt : r < 9) : s ≤ 8 := by
  by_contra! h
  obtain ⟨V,sub,mi⟩ := extractMinimal d.cover
  have le := p.displayed _ sub mi.1
  have size := d.card
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [eq] at mi
  have irr := Digit.throughNine _ d.good (by omega) ⟨c,mi⟩
  obtain ⟨T,ts,st,f,cov⟩ := p.free
  exact irr.2.2 ⟨T,Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun e => by rw [e] at st;omega⟩,f,cov⟩

theorem sixSeven (d : Display D 2 3 a c b) (sz : D.card = 8)
    (p : Sizes (output D 2 3) c r s) (lt : r < 9)
    (which : D = sixSet 8 ∨ D = sixSet 24) : r = 7 ∧ (s = 7 ∨ s = 8) := by
  have sub : Seed8_7.T0 ⊆ output D 2 3 := by
    rcases which with rfl|rfl <;> decide +kernel
  have low := freeLower d.good (by decide : 7 ≤ 8) (by
    rcases which with rfl|rfl <;> decide +kernel)
  obtain ⟨T,ts,st,f,cov⟩ := p.free
  obtain ⟨V,vs,sv,fix⟩ := p.fixed
  have minR := low T ts f cov
  have minS := low V vs c fix
  have maxR := p.lower _ sub _ Seed8_7.cv0
  rw [show Seed8_7.T0.card = 7 by decide +kernel] at maxR
  have maxS := d.belowNine sz p lt
  omega

/-- Theorem 18(2), both necessity and the seven explicit realizations. -/
theorem partTwo (r s : ℕ) : Occurs 8 r s ↔
    (r=5 ∧ (s=5 ∨ s=8)) ∨ (r=6 ∧ (s=6 ∨ s=7)) ∨
    (r=7 ∧ (s=7 ∨ s=8)) ∨ (r=9 ∧ s=9) := by
  constructor
  · intro h
    obtain ⟨lo,mid,hi⟩ := h.bounds
    by_cases lt : r < 9
    · obtain ⟨D,sz,A,E,a,c,b,d,p⟩ := h
      obtain ⟨lc,ss,two,cases⟩ := d.shrink sz p lt
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rcases sixCases d ss two sz with h8|h24|h72
        · exact Or.inr (Or.inr (Or.inl (sixSeven d sz p lt (Or.inl h8))))
        · exact Or.inr (Or.inr (Or.inl (sixSeven d sz p lt (Or.inr h24))))
        · have eq := h72.trans (show sixSet 72 = Seed8_6.D by decide +kernel)
          subst D
          exact Or.inr (Or.inl (sixBoth d p))
      · exact (noTwelve d lc ss).elim
      · exact Or.inl (eighteen d lc ss sz p)
    · omega
  · obtain ⟨a,b,c,d,e,f,g⟩ := eightWitnesses
    rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩)
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g

#print axioms Display.belowNine
#print axioms sixSeven
#print axioms partTwo
end Deletion.BinarySizes
