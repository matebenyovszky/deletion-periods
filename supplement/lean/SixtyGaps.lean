import ThroughNine
namespace Deletion.Digit
set_option autoImplicit false
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def gap (a : ℕ → ℤ) (x : ℤ) :=
  x%3 ≠ a 3%3 ∧ x%4 ≠ a 4%4 ∧ x%6 ≠ a 6%6 ∧ x%12 ≠ a 12%12

/-- Two distinct classes modulo six remain represented among the gaps. -/
private theorem twoGaps (a : ℕ → ℤ) : ∃ b c : ℤ, gap a b ∧ gap a c ∧ b%6 ≠ c%6 := by
  let R : Finset ℤ := {0,1,2,3,4,5}
  have test : ∀ i ∈ ({0,1,2} : Finset ℤ), ∀ k ∈ R, ∀ l ∈ R, ∃ x ∈ R, ∃ y ∈ R,
      (x%3 ≠ i ∧ x%6 ≠ k ∧ x%6 ≠ l) ∧ (y%3 ≠ i ∧ y%6 ≠ k ∧ y%6 ≠ l) ∧ x%6 ≠ y%6 := by
    unfold R
    decide +kernel
  have inside (z : ℤ) : z%6 ∈ R := by simp only [R,mem_insert,mem_singleton]; omega
  obtain ⟨x,_,y,_,hx,hy,hxy⟩ := test (a 3%3) (by simp only [mem_insert,mem_singleton];omega)
    _ (inside (a 6)) _ (inside (a 12))
  have lift (z : ℤ) (hz : z%3 ≠ a 3%3 ∧ z%6 ≠ a 6%6 ∧ z%6 ≠ a 12%6) :
      ∃ b : ℤ, gap a b ∧ b%6 = z%6 := by
    by_cases h : z%4 = a 4%4
    · exact ⟨z+6,by unfold gap; omega,by omega⟩
    · exact ⟨z,by unfold gap; omega,rfl⟩
  obtain ⟨b,hb,eb⟩ := lift x hx
  obtain ⟨c,hc,ec⟩ := lift y hy
  exact ⟨b,c,hb,hc,by omega⟩

private def fiveRows (a : ℕ → ℤ) (b : ℤ) :=
  chip (b%2) (a 10%2) 1 + chip (b%3) (a 15%3) 1 + chip (b%4) (a 20%4) 1 +
  chip (b%6) (a 30%6) 1 + chip (b%12) (a 60%12) 1

private theorem needFour {D : Finset ℕ} {a : ℕ → ℤ}
    (cov : Covers D a) (sub : D ⊆ divisors 60) (no : 2 ∉ D)
    {b : ℤ} (hb : gap a b) : 4 ≤ fiveRows a b := by
  let A : Finset ℕ := {3,4,6,12,5,10,15,20,30,60}
  have incl : D ⊆ A := by
    rw [show A = (divisors 60).erase 2 by unfold A;decide +kernel]
    exact fun m hm => mem_erase.mpr ⟨fun h => no (h ▸ hm),sub hm⟩
  have le := column (e:=12) (w:=5) cov incl (by decide) (by decide) (by unfold A; decide +kernel) b
  simp [A,Finset.sum_insert] at le
  change 5 ≤ chip (b%3) (a 3%3) 5 + (chip (b%4) (a 4%4) 5 +
    (chip (b%6) (a 6%6) 5 + (chip (b%12) (a 12%12) 5 +
    (chip (b%1) (a 5%1) 1 + (chip (b%2) (a 10%2) 1 +
    (chip (b%3) (a 15%3) 1 + (chip (b%4) (a 20%4) 1 +
    (chip (b%6) (a 30%6) 1 + chip (b%12) (a 60%12) 1)))))))) at le
  obtain ⟨h3,h4,h6,h12⟩ := hb
  have zero {x y : ℤ} (h : x ≠ y) : chip x y 5 = 0 := if_neg h
  rw [zero h3,zero h4,zero h6,zero h12,show chip (b%1) (a 5%1) 1 = 1 by simp [chip]] at le
  unfold fiveRows
  omega

theorem needTwo60 {D : Finset ℕ} (sub : D ⊆ divisors 60) (mi : MIN D) : 2 ∈ D := by
  obtain ⟨a,cov,_⟩ := mi
  by_contra no
  obtain ⟨b,c,hb,hc,ne⟩ := twoGaps a
  have p := needFour cov sub no hb
  have q := needFour cov sub no hc
  have single {x y : ℤ} (r : ℤ) (h : x ≠ y) : chip x r 1 + chip y r 1 ≤ 1 := by
    unfold chip
    split_ifs <;> omega
  have loose (x y r : ℤ) : chip x r 1 + chip y r 1 ≤ 2 := by
    unfold chip
    split_ifs <;> omega
  have u := single (a 30%6) ne
  have v := single (a 60%12) (show b%12 ≠ c%12 by omega)
  unfold fiveRows at p q
  by_cases h : b%3 = c%3
  · have l := single (a 10%2) (show b%2 ≠ c%2 by omega)
    have r := single (a 20%4) (show b%4 ≠ c%4 by omega)
    have t := loose (b%3) (c%3) (a 15%3)
    omega
  · have t := single (a 15%3) h
    have l := loose (b%2) (c%2) (a 10%2)
    have r := loose (b%4) (c%4) (a 20%4)
    omega

#print axioms needTwo60
end Deletion.Digit
