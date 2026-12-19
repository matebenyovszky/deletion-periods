import BinaryRanges
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a c : ℕ → ℤ} {b : ℕ}

/-- Two high rows lie on the two lifts of one class modulo four.
A private point of the 8-row forces the other lift into the 24-row. -/
theorem sibling (d : Display Seed8_6.D 2 3 a c b) :
    a 8%4 = a 24%4 ∧ a 8%8 ≠ a 24%8 := by
  obtain ⟨x,hx⟩ := witness d.irr d.original (show 8 ∈ Seed8_6.D by decide +kernel)
  have x8 : x%8 = a 8%8 := hx.1
  obtain ⟨m,hm,hit⟩ := d.original (x+36)
  have only : ∀ i ∈ Seed8_6.D, i = 8 ∨ i = 24 ∨ i ∣ 36 := by decide +kernel
  rcases only _ hm with rfl|rfl|dv
  · have e : (x+36)%8 = a 8%8 := hit
    omega
  · have e : (x+36)%24 = a 24%24 := hit
    omega
  · have eq : x ≡ x+36 [ZMOD (m:ℤ)] :=
      Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv)
        (show x ≡ x+36 [ZMOD (↑(36:ℕ):ℤ)] from by change x%36 = (x+36)%36;omega)
    have e := hx.2 m hm (eq.trans hit)
    subst m
    exact ((by decide : ¬ (8:ℕ) ∣ 36) dv).elim

theorem siblingParity (d : Display Seed8_6.D 2 3 a c b) :
    a 6%2 ≠ a 2%2 ∧ a 6%3 ≠ a 3%3 ∧ a 8%2 ≠ a 2%2 ∧
    a 24%3 ≠ a 3%3 ∧ a 24%3 ≠ a 6%3 := by
  have two : 2 ∈ Seed8_6.D := by decide +kernel
  have three : 3 ∈ Seed8_6.D := by decide +kernel
  have six : 6 ∈ Seed8_6.D := by decide +kernel
  obtain ⟨x,hx⟩ := witness d.irr d.original six
  obtain ⟨y,hy⟩ := witness d.irr d.original (show 8 ∈ Seed8_6.D by decide +kernel)
  obtain ⟨z,hz⟩ := witness d.irr d.original (show 24 ∈ Seed8_6.D by decide +kernel)
  have x6 : x%6 = a 6%6 := hx.1
  have y8 : y%8 = a 8%8 := hy.1
  have z24 : z%24 = a 24%24 := hz.1
  have x2 : x%2 ≠ a 2%2 := fun h => (by decide : (2:ℕ) ≠ 6) (hx.2 _ two h)
  have x3 : x%3 ≠ a 3%3 := fun h => (by decide : (3:ℕ) ≠ 6) (hx.2 _ three h)
  have y2 : y%2 ≠ a 2%2 := fun h => (by decide : (2:ℕ) ≠ 8) (hy.2 _ two h)
  have z2 : z%2 ≠ a 2%2 := fun h => (by decide : (2:ℕ) ≠ 24) (hz.2 _ two h)
  have z3 : z%3 ≠ a 3%3 := fun h => (by decide : (3:ℕ) ≠ 24) (hz.2 _ three h)
  have z6 : z%6 ≠ a 6%6 := fun h => (by decide : (6:ℕ) ≠ 24) (hz.2 _ six h)
  have neq : z%3 ≠ a 6%3 := fun h => z6 (eqSix (by omega) h)
  omega

#print axioms sibling
#print axioms siblingParity
end Deletion.BinarySizes
