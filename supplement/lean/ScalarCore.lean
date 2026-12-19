import Residual144

namespace Deletion.Digit.Scalar
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Finset

/-- Two lifts of the same residue. Bounding their minimum charges at most
half the total and avoids at least a largest single weight. -/
def clip (a b c d : ℕ) : ℕ :=
  min ((a+b+c+d)/2) (a+b+c+d - max (max a b) (max c d))

def δ (a b c d : ℕ) : ℕ := min (min a b) (min c d)

def bottom (a b c u v : ℕ) : ℕ :=
  min (min ((a+b+c+u)/2) (a+b+c+u - max (max a b) c)) (a+b+c+v)

def weight (E : Finset ℕ) (m w : ℕ) : ℕ := if m ∈ E then w else 0
def base (E : Finset ℕ) : ℕ :=
  weight E 3 3 + weight E 9 1 + weight E 6 3 + weight E 18 1
def top (E : Finset ℕ) : ℕ :=
  clip (weight E 16 9) (weight E 48 3) (weight E 144 1) 0
def mid (E : Finset ℕ) : ℕ :=
  clip (weight E 8 9) (weight E 24 3) (weight E 72 1) (top E)
def extra (E : Finset ℕ) : ℕ :=
  δ (weight E 8 9) (weight E 24 3) (weight E 72 1) (top E)
def coarse (E : Finset ℕ) : ℕ :=
  base E + bottom (weight E 4 9) (weight E 12 3) (weight E 36 1) (mid E) (extra E)

theorem clipBound {a b c d x : ℕ} (tot : 2*x ≤ a+b+c+d)
    (A : x ≤ b+c+d) (B : x ≤ a+c+d) (C : x ≤ a+b+d) (D : x ≤ a+b+c) :
    x ≤ clip a b c d := by
  unfold clip
  omega

theorem clipSubadd {a b c d g h i j r s t u : ℕ}
    (sa : a+g ≤ r) (sb : b+h ≤ s) (sc : c+i ≤ t) (sd : d+j ≤ u) :
    clip a b c d + clip g h i j ≤ clip r s t u := by
  apply clipBound
  all_goals unfold clip; omega

theorem chipLe (x r : ℤ) (w : ℕ) : chip x r w ≤ w := by
  unfold chip
  split <;> omega

theorem chipPair {x y : ℤ} (ne : x ≠ y) (r : ℤ) (w : ℕ) :
    chip x r w + chip y r w ≤ w := by
  unfold chip
  split_ifs <;> omega

theorem spare {x y : ℤ} (ne : x ≠ y) (r : ℤ) (w i j : ℕ) :
    min (chip x r w + i) (chip y r w + j) ≤ i+j := by
  unfold chip
  split_ifs <;> omega

/-- No ordering of the weights is required. -/
theorem cheapPair {x y : ℤ} (ne : x ≠ y) (p q r s : ℤ) (a b c d : ℕ) :
    min (chip x p a + chip x q b + chip x r c + chip x s d)
        (chip y p a + chip y q b + chip y r c + chip y s d) ≤ clip a b c d := by
  have ha := chipPair ne p a
  have hb := chipPair ne q b
  have hc := chipPair ne r c
  have hd := chipPair ne s d
  apply clipBound
  · omega
  · have := spare ne p a (chip x q b + chip x r c + chip x s d)
      (chip y q b + chip y r c + chip y s d)
    omega
  · have := spare ne q b (chip x p a + chip x r c + chip x s d)
      (chip y p a + chip y r c + chip y s d)
    omega
  · have := spare ne r c (chip x p a + chip x q b + chip x s d)
      (chip y p a + chip y q b + chip y s d)
    omega
  · have := spare ne s d (chip x p a + chip x q b + chip x r c)
      (chip y p a + chip y q b + chip y r c)
    omega

/-- Final split. The two residual values have a bounded sum, and at
least one has a small upper bound. They may both be positive. -/
theorem lastPair {x y : ℤ} (ne : x ≠ y) (p q r : ℤ) (a b c : ℕ)
    {i j u v : ℕ} (sum : i+j ≤ u) (small : min i j ≤ v) :
    min (chip x p a + chip x q b + chip x r c + i)
        (chip y p a + chip y q b + chip y r c + j) ≤ bottom a b c u v := by
  have ha := chipPair ne p a
  have hb := chipPair ne q b
  have hc := chipPair ne r c
  have sa := spare ne p a (chip x q b + chip x r c + i)
    (chip y q b + chip y r c + j)
  have sb := spare ne q b (chip x p a + chip x r c + i)
    (chip y p a + chip y r c + j)
  have sc := spare ne r c (chip x p a + chip x q b + i)
    (chip y p a + chip y q b + j)
  unfold bottom
  omega

#print axioms clipSubadd
#print axioms cheapPair
#print axioms lastPair
end Deletion.Digit.Scalar
