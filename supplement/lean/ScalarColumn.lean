import ScalarTop
namespace Deletion.Digit.Scalar
open Finset GridCover
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def charge (E : Finset ℕ) (a : ℕ → ℤ) (x : ℤ) (m : ℕ) :=
  chip (x%(↑(m.gcd 16):ℤ)) (a m%(↑(m.gcd 16):ℤ)) (weight E m (9 / period 16 m))

private theorem sumCharge {E : Finset ℕ} (sub : E ⊆ divisors 144)
    (a : ℕ → ℤ) (x : ℤ) :
    (∑ m ∈ E, row 16 9 x a m) = ∑ m ∈ divisors 144, charge E a x m := by
  have eq : (divisors 144).filter (· ∈ E) = E := by
    ext m
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  conv_lhs => rw [← eq,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases h : m ∈ E <;> simp [h,row,charge,weight,chip]

theorem boundColumn {E : Finset ℕ} {a : ℕ → ℤ}
    (sub : E ⊆ divisors 144) (cov : Covers E a) (x : ℤ) (miss : x%2 ≠ a 2%2) :
    9 ≤ base E + lane E a x 4 + lane E a x 8 + lane E a x 16 := by
  have le := column (e:=16) (w:=9) cov (Subset.refl _) (by decide) (by decide)
    (fun _ hm => (mem_filter.mp (sub hm)).2.2) x
  rw [sumCharge sub] at le
  have eq : divisors 144 = {2,3,9,6,18,4,12,36,8,24,72,16,48,144} := by decide +kernel
  rw [eq] at le
  simp [Finset.sum_insert] at le
  let f := charge E a x
  have z : f 2 = 0 := by
    change chip (x%2) (a 2%2) (weight E 2 9) = 0
    exact if_neg miss
  have b3 : f 3 = weight E 3 3 := by
    change chip (x%1) (a 3%1) (weight E 3 3) = _
    simp [chip]
  have b9 : f 9 = weight E 9 1 := by
    change chip (x%1) (a 9%1) (weight E 9 1) = _
    simp [chip]
  have b6 : f 6 ≤ weight E 6 3 := chipLe _ _ _
  have b18 : f 18 ≤ weight E 18 1 := chipLe _ _ _
  have low : 9 ≤ f 2 + (f 3 + (f 9 + (f 6 + (f 18 + (f 4 + (f 12 + (f 36 +
      (f 8 + (f 24 + (f 72 + (f 16 + (f 48 + f 144)))))))))))) := le
  unfold base
  change 9 ≤ weight E 3 3 + weight E 9 1 + weight E 6 3 + weight E 18 1 +
    (f 4 + f 12 + f 36) + (f 8 + f 24 + f 72) + (f 16 + f 48 + f 144)
  omega

#print axioms boundColumn
end Deletion.Digit.Scalar
