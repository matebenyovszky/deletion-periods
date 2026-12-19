import NeedTwo
namespace Deletion.Digit
set_option autoImplicit false
open Finset
set_option maxHeartbeats 6000000

theorem noTen {n : ℕ} (hn : n = 72 ∨ n = 108) {D : Finset ℕ}
    (sub : D ⊆ divisors n) (sz : D.card = 10) (mi : MIN D) : False := by
  have eq := tenShape hn sub sz mi
  have h : 2 ∈ D := by
    rcases hn with rfl|rfl
    · exact needTwo72 sub mi
    · exact needTwo108 sub mi
  rw [eq] at h
  exact notMem_erase _ _ h

def SixPairs : Prop :=
  ∀ S ∈ powersetCard 2 smallFour, ¬ Bad 72 (divisors 72 \ S)

theorem pairCount : (powersetCard 2 smallFour).card = 6 := by
  rw [card_powersetCard]
  decide +kernel

def LastTen : Prop :=
  ∀ n ∈ ({60,144} : Finset ℕ), ∀ D ∈ (divisors n).powerset, F n + 2 ≤ 10 →
    D.card = 10 → D.lcm id = n → ¬ Five.D ⊆ D → passes n D → Pin.Clear D → ¬ Bad n D

theorem sixAndTwo :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔ SixPairs ∧ LastTen := by
  constructor
  · intro h
    constructor
    · intro S hs bad
      have sub : S ⊆ divisors 72 :=
        (mem_powersetCard.mp hs).1.trans (by decide +kernel : smallFour ⊆ divisors 72)
      have good : Good (divisors 72 \ S) :=
        fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).2.1
      have cnt : (divisors 72 \ S).card ≤ 10 := by
        rw [card_sdiff_of_subset sub,(mem_powersetCard.mp hs).2]; decide +kernel
      obtain ⟨mi,red⟩ := restore bad (by decide)
        (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).2.2)
      exact (h _ good cnt mi).2.2 red
    · intro n hn D sub b sz lc ns p _
      exact (finalFour.mp h).2 n
        ((by decide : ({60,144} : Finset ℕ) ⊆ {60,72,108,144}) hn) D sub b sz lc ns p
  · rintro ⟨nine,ten⟩
    apply finalFour.mpr
    constructor
    · intro n hn D sub _ sz _ _ _ bad
      obtain rfl : n = 72 := mem_singleton.mp hn
      have incl := mem_powerset.mp sub
      have mi := (restore bad (by decide) (fun _ hm => (mem_filter.mp (incl hm)).2.2)).1
      have shape := (nineShape incl sz mi).resolve_left (not_not.mpr (needTwo72 incl mi))
      have cnt : (divisors 72 \ D).card = 2 := by
        rw [card_sdiff_of_subset incl,sz]; decide +kernel
      have goal := nine _ (mem_powersetCard.mpr ⟨shape,cnt⟩)
      rw [Finset.sdiff_sdiff_eq_self incl] at goal
      exact goal bad
    · intro n hn D sub b sz lc ns p bad
      have incl := mem_powerset.mp sub
      have g : Good D := fun _ h => (mem_filter.mp (incl h)).2.1
      have pos : 0 < n := lc ▸ Nat.pos_of_ne_zero (nonzero g)
      have mi := (restore bad pos (fun _ hm => (mem_filter.mp (incl hm)).2.2)).1
      by_cases h : n = 72 ∨ n = 108
      · exact noTen h incl sz mi
      have alt : n ∈ ({60,144} : Finset ℕ) := by
        simp only [mem_insert,mem_singleton] at hn ⊢
        omega
      exact ten n alt D sub b sz lc ns p (Pin.clearOfMin mi (by omega)) bad

#print axioms noTen
#print axioms pairCount
#print axioms sixAndTwo
end Deletion.Digit
