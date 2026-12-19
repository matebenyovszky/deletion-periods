import ScalarMiddle
import ScalarColumn

namespace Deletion.Digit.Scalar
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem lane4same (E : Finset ℕ) (a : ℕ → ℤ) {x y : ℤ} (e : x%4=y%4) :
    lane E a x 4 = lane E a y 4 := by
  unfold lane
  simp only [Nat.cast_ofNat,e]

private theorem lane8same (E : Finset ℕ) (a : ℕ → ℤ) {x y : ℤ} (e : x%8=y%8) :
    lane E a x 8 = lane E a y 8 := by
  unfold lane
  simp only [Nat.cast_ofNat,e]

/-- On the parity not covered by modulus 2, all eight columns must have
capacity at least nine. Compress the columns in pairs, keeping the smaller
capacity at each stage. The last two residual loads need not coincide. -/
theorem necessary {E : Finset ℕ} {a : ℕ → ℤ}
    (sub : E ⊆ divisors 144) (cov : Covers E a) : 9 ≤ coarse E := by
  obtain ⟨t,pick⟩ := singleParent E a
  let c (v : ℤ) := cost v (a 8) (a 24) (a 72) t
    (weight E 8 9) (weight E 24 3) (weight E 72 1) (top E)
  let d (v : ℤ) := both v (a 8) (a 24) (a 72) t
    (weight E 8 9) (weight E 24 3) (weight E 72 1) (top E)
  have first (v : ℤ) (miss : v%2 ≠ a 2%2) : 9 ≤ base E + lane E a v 4 + c v := by
    obtain ⟨x,hx,pay⟩ := pick v
    have low := boundColumn sub cov x (by omega)
    rw [lane4same E a (show x%4=v%4 by omega), lane8same E a hx] at low
    change 9 ≤ base E + lane E a v 4 + (lane E a v 8 + chip (v%8) (t%8) (top E))
    omega
  have second (v : ℤ) (miss : v%2 ≠ a 2%2) : 9 ≤ base E + lane E a v 4 + d v := by
    have left := first v miss
    have right := first (v+4) (by omega)
    rw [lane4same E a (show (v+4)%4=v%4 by omega)] at right
    change 9 ≤ base E + lane E a v 4 + min (c v) (c (v+4))
    omega
  let x := a 2+1
  have sum : d x + d (x+2) ≤ mid E := middleSum _ _ _ _ _ _ _ _ _
  have small : min (d x) (d (x+2)) ≤ extra E := middleSmall _ _ _ _ _ _ _ _ _
  have h := lastPair (x:=x%4) (y:=(x+2)%4) (by omega)
    (a 4%4) (a 12%4) (a 36%4) (weight E 4 9) (weight E 12 3) (weight E 36 1) sum small
  change min (lane E a x 4 + d x) (lane E a (x+2) 4 + d (x+2)) ≤
    bottom (weight E 4 9) (weight E 12 3) (weight E 36 1) (mid E) (extra E) at h
  have low := second x (by unfold x;omega)
  have high := second (x+2) (by unfold x;omega)
  unfold coarse
  omega

/-- Only the finite scalar test on the remaining sets is now required. -/
theorem finish (check : ∀ D, remains D → ∀ z ∈ D, z ≠ 2 → coarse (D.erase z) < 9) :
    ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  apply finish144
  intro D h z hz nz a cov
  exact (check D h z hz nz).not_ge (necessary ((erase_subset _ _).trans h.1) cov)

#print axioms necessary
#print axioms finish
end Deletion.Digit.Scalar
