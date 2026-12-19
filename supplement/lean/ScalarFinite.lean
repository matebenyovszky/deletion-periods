import ScalarBound
namespace Deletion.Digit.Scalar
open Finset
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

/-- It suffices to use only the fibre of width two from passes. -/
def screen (D : Finset ℕ) : Prop :=
  ¬ Pin.Base D ∧ ((3 ∈ D ∧ 6 ∈ D) ∨ (9 ∈ D ∧ 18 ∈ D)) ∧
  ¬ ({2,3,6,9,18,36} : Finset ℕ) ⊆ D ∧
  ¬ ({2,4,8,16} : Finset ℕ) ⊆ D ∧
  ¬ (({2,4,8,9,18,24} : Finset ℕ) ⊆ D ∧ (3 ∈ D ∨ 6 ∈ D ∨ 12 ∈ D)) ∧
  ¬ shortPair D ∧ 2 ≤ ∑ m ∈ D, cap 72 2 m

instance (D : Finset ℕ) : Decidable (screen D) := by
  unfold screen Pin.Base shortPair
  infer_instance

theorem passesScreen {D : Finset ℕ} (h : remains D) : screen D := by
  obtain ⟨_,_,_,p,_,nb,dup,c36,c16,c24,sh⟩ := h
  exact ⟨nb,dup,c36,c16,c24,sh,p.2 72 (by decide) (by decide) (by decide)⟩

def pool : Finset ℕ := {3,4,6,8,9,12,16,18,24,36,48,72,144}

theorem finiteCheck : ∀ A ∈ powersetCard 9 pool, screen (insert 2 A) →
    ∀ z ∈ A, coarse ((insert 2 A).erase z) < 9 := by
  decide +kernel

theorem exclusion : ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  apply finish
  intro D h z hz nz
  have two := h.2.2.2.2.1
  have incl : D.erase 2 ⊆ pool := by
    rw [show pool = (divisors 144).erase 2 by decide +kernel]
    exact erase_subset_erase _ h.1
  have cnt : (D.erase 2).card = 9 := by rw [card_erase_of_mem two,h.2.1]
  have test := finiteCheck _ (mem_powersetCard.mpr ⟨incl,cnt⟩)
  rw [insert_erase two] at test
  exact test (passesScreen h) z (mem_erase.mpr ⟨nz,hz⟩)

#print axioms finiteCheck
#print axioms exclusion
end Deletion.Digit.Scalar
