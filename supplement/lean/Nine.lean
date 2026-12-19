import Refined
namespace Deletion.Digit
set_option autoImplicit false
open Finset

def atSize (k : ℕ) (Ns : Finset ℕ) : Prop :=
  ∀ n ∈ Ns, ∀ D ∈ (divisors n).powerset, F n + 2 ≤ k →
    D.card = k → D.lcm id = n → ¬ Five.D ⊆ D → passes n D → ¬ Bad n D

/-- Only two periods can occur at the first open size. -/
theorem ninePeriods {n : ℕ} (hn : n ∈ remaining) (weight : F n + 2 ≤ 9) :
    n = 72 ∨ n = 96 := by
  have check : ∀ i ∈ remaining, F i + 2 ≤ 9 → i = 72 ∨ i = 96 := by decide +kernel
  exact check n hn weight

theorem twoSizes :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔
      (atSize 9 {72} ∧ atSize 9 {96}) ∧ atSize 10 remaining := by
  rw [← refinedThreshold]
  constructor
  · intro test
    have nineCase (n : ℕ) (hn : n ∈ remaining) : atSize 9 {n} := by
      intro i hi D sub b sz lc ns p
      have eq := mem_singleton.mp hi
      rw [eq] at sub b lc p ⊢
      exact test n hn D sub (by omega) sz.ge (by omega) lc ns p
    refine ⟨⟨nineCase 72 (by decide),nineCase 96 (by decide)⟩,?_⟩
    intro n hn D sub b sz lc ns p
    exact test n hn D sub (by omega) (by omega) sz.le lc ns p
  · rintro ⟨⟨left,right⟩,ten⟩ n hn D sub b lo hi lc ns p
    by_cases h : D.card = 10
    · exact ten n hn D sub (by omega) h lc ns p
    have sz : D.card = 9 := by omega
    rw [sz] at b
    rcases ninePeriods hn b with rfl|rfl
    · exact left 72 (by decide) D sub b sz lc ns p
    · exact right 96 (by decide) D sub b sz lc ns p

#print axioms ninePeriods
#print axioms twoSizes
end Deletion.Digit
