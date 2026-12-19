import ScalarCore
namespace Deletion.Digit.Scalar
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000

def cost (x p q r s : ℤ) (a b c d : ℕ) :=
  chip (x%8) (p%8) a + chip (x%8) (q%8) b + chip (x%8) (r%8) c + chip (x%8) (s%8) d

def both (x p q r s : ℤ) (a b c d : ℕ) :=
  min (cost x p q r s a b c d) (cost (x+4) p q r s a b c d)

private theorem localBound (x p q r s : ℤ) (a b c d : ℕ) :
    both x p q r s a b c d ≤ clip (chip (x%4) (p%4) a) (chip (x%4) (q%4) b)
      (chip (x%4) (r%4) c) (chip (x%4) (s%4) d) := by
  have restrict {y : ℤ} (e : y%4 = x%4) (z : ℤ) (w : ℕ) :
      chip (y%8) (z%8) w = chip (y%8) (z%8) (chip (x%4) (z%4) w) := by
    unfold chip
    split_ifs <;> omega
  have e : (x+4)%4=x%4 := by omega
  unfold both cost
  rw [restrict (y:=x) rfl p a,restrict (y:=x) rfl q b,restrict (y:=x) rfl r c,restrict (y:=x) rfl s d,
    restrict e p a,restrict e q b,restrict e r c,restrict e s d]
  exact cheapPair (by omega) _ _ _ _ _ _ _ _

theorem middleSum (x p q r s : ℤ) (a b c d : ℕ) :
    both x p q r s a b c d + both (x+2) p q r s a b c d ≤ clip a b c d := by
  have ne : x%4 ≠ (x+2)%4 := by omega
  apply (Nat.add_le_add (localBound x p q r s a b c d) (localBound (x+2) p q r s a b c d)).trans
  exact clipSubadd (chipPair ne _ _) (chipPair ne _ _) (chipPair ne _ _) (chipPair ne _ _)

private theorem avoidThree (x p q r : ℤ) :
    ∃ y : ℤ, (y=x ∨ y=x+4 ∨ y=x+2 ∨ y=x+2+4) ∧
      y%8 ≠ p%8 ∧ y%8 ≠ q%8 ∧ y%8 ≠ r%8 := by
  by_contra! h
  have h0 := h x (by omega)
  have h1 := h (x+4) (by omega)
  have h2 := h (x+2) (by omega)
  have h3 := h (x+2+4) (by omega)
  omega

/-- Among four columns one can avoid any three specified weights.
Consequently their minimum load cannot exceed the smallest weight. -/
theorem middleSmall (x p q r s : ℤ) (a b c d : ℕ) :
    min (both x p q r s a b c d) (both (x+2) p q r s a b c d) ≤ δ a b c d := by
  have le (y : ℤ) (hy : y=x ∨ y=x+4 ∨ y=x+2 ∨ y=x+2+4) :
      min (both x p q r s a b c d) (both (x+2) p q r s a b c d) ≤ cost y p q r s a b c d := by
    unfold both
    rcases hy with rfl|rfl|rfl|rfl <;> omega
  unfold δ
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · obtain ⟨y,hy,nq,nr,ns⟩ := avoidThree x q r s
    apply (le y hy).trans
    unfold cost
    rw [show chip (y%8) (q%8) b = 0 from if_neg nq,
      show chip (y%8) (r%8) c = 0 from if_neg nr,show chip (y%8) (s%8) d = 0 from if_neg ns]
    simpa using chipLe (y%8) (p%8) a
  · obtain ⟨y,hy,np,nr,ns⟩ := avoidThree x p r s
    apply (le y hy).trans
    unfold cost
    rw [show chip (y%8) (p%8) a = 0 from if_neg np,
      show chip (y%8) (r%8) c = 0 from if_neg nr,show chip (y%8) (s%8) d = 0 from if_neg ns]
    simpa using chipLe (y%8) (q%8) b
  · obtain ⟨y,hy,np,nq,ns⟩ := avoidThree x p q s
    apply (le y hy).trans
    unfold cost
    rw [show chip (y%8) (p%8) a = 0 from if_neg np,
      show chip (y%8) (q%8) b = 0 from if_neg nq,show chip (y%8) (s%8) d = 0 from if_neg ns]
    simpa using chipLe (y%8) (r%8) c
  · obtain ⟨y,hy,np,nq,nr⟩ := avoidThree x p q r
    apply (le y hy).trans
    unfold cost
    rw [show chip (y%8) (p%8) a = 0 from if_neg np,
      show chip (y%8) (q%8) b = 0 from if_neg nq,show chip (y%8) (r%8) c = 0 from if_neg nr]
    simpa using chipLe (y%8) (s%8) d

#print axioms middleSum
#print axioms middleSmall
end Deletion.Digit.Scalar
