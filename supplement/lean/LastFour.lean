import BinaryRigid
namespace Deletion.Digit
set_option autoImplicit false
open Finset

/-- This entire block of the finite search is unnecessary. -/
theorem primeCase {p a k : ℕ} (hp : p.Prime) (odd : Odd p) :
    atSize k {p*2^a} := by
  intro i hi D sub b sz lc ns passesD bad
  have g : Good D := fun _ h => (mem_filter.mp (mem_powerset.mp sub h)).2.1
  have per := lc.trans (mem_singleton.mp hi)
  have mi : MIN D := by
    have pos : 0 < i := lc ▸ Nat.pos_of_ne_zero (nonzero g)
    exact (restore bad pos (fun _ hm => by rw [← lc];exact dvd_lcm hm)).1
  exact BinaryTail.noSlack hp odd g mi per (by rw [lc,sz];exact b)

theorem nine96 : atSize 9 {96} := primeCase (p:=3) (a:=5) (by decide) (by exact ⟨1,rfl⟩)
theorem ten96 : atSize 10 {96} := primeCase (p:=3) (a:=5) (by decide) (by exact ⟨1,rfl⟩)
theorem ten192 : atSize 10 {192} := primeCase (p:=3) (a:=6) (by decide) (by exact ⟨1,rfl⟩)

theorem finalFour :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔
      atSize 9 {72} ∧ atSize 10 {60,72,108,144} := by
  rw [twoSizes]
  constructor
  · rintro ⟨⟨a,_⟩,b⟩
    refine ⟨a,?_⟩
    intro n hn
    have h : ({60,72,108,144} : Finset ℕ) ⊆ remaining := by decide +kernel
    exact b n (h hn)
  · rintro ⟨x,y⟩
    refine ⟨⟨x,nine96⟩,?_⟩
    intro n hn
    have h : n = 96 ∨ n = 192 ∨ n ∈ ({60,72,108,144} : Finset ℕ) := by
      simp only [remaining,mem_insert,mem_singleton] at hn ⊢
      grind
    rcases h with rfl|rfl|hm
    · exact ten96 96 (by decide)
    · exact ten192 192 (by decide)
    · exact y n hm

#print axioms primeCase
#print axioms finalFour
end Deletion.Digit
