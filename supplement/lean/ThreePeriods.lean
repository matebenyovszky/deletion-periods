import PeriodBound
import Five

namespace Deletion.Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Finset

def threePeriods : Finset ℕ := {24,36,48}

theorem screenEight : ∀ i : Fin 65, 0 < i.val →
    F i.val + 2 ≤ 8 → F i.val + 2 ≤ (divisors i.val).card → i.val ∈ threePeriods := by
  decide +kernel

/-- Only residue-independent alternatives. No cover search occurs here. -/
def casesEight (N : ℕ) : Prop :=
  ∀ D ∈ (divisors N).powerset, F N + 2 ≤ D.card → D.card ≤ 8 →
    (Five.D ⊆ D ∧ 5 < D.card) ∨
    (2 ∈ D ∧ 3 ∈ D ∧ 6 ∈ D ∧ 8 ∈ D ∧ 24 ∈ D ∧ 16 ∈ D ∧ (4 ∈ D ∨ 12 ∈ D)) ∨
    (N = 48 ∧ ({2,4,8,16} : Finset ℕ) ⊆ D ∧ 7 < D.card) ∨
    (D ⊆ ({3,4,6,8,12,16,24,48} : Finset ℕ))
instance (N : ℕ) : Decidable (casesEight N) := by unfold casesEight; infer_instance

theorem check24 : casesEight 24 := by decide +kernel
theorem check36 : casesEight 36 := by decide +kernel
theorem check48 : casesEight 48 := by decide +kernel

theorem reduceEight {D : Finset ℕ} (g : Good D) (mi : MIN D)
    (red : Reducible D) (small : D.card ≤ 8) :
    (Five.D ⊆ D ∧ 5 < D.card) ∨
    (2 ∈ D ∧ 3 ∈ D ∧ 6 ∈ D ∧ 8 ∈ D ∧ 24 ∈ D ∧ 16 ∈ D ∧ (4 ∈ D ∨ 12 ∈ D)) ∨
    (D.lcm id = 48 ∧ ({2,4,8,16} : Finset ℕ) ⊆ D ∧ 7 < D.card) ∨
    (D ⊆ ({3,4,6,8,12,16,24,48} : Finset ℕ)) := by
  have pos := Nat.pos_of_ne_zero (nonzero g)
  obtain ⟨_,sub,b⟩ := periods g mi red (by omega)
  have le : D.lcm id ≤ 64 := (periodBound (nonzero g)).trans
    (Nat.pow_le_pow_right (by decide) (by omega : F (D.lcm id) ≤ 6))
  have p : D.lcm id ∈ threePeriods :=
    screenEight ⟨D.lcm id,by omega⟩ pos (b.trans small) (b.trans (card_le_card sub))
  have test : casesEight (D.lcm id) := by
    simp only [threePeriods,mem_insert,mem_singleton] at p
    rcases p with eq|eq|eq
    · rw [eq]; exact check24
    · rw [eq]; exact check36
    · rw [eq]; exact check48
  exact test D (mem_powerset.mpr sub) b small

#print axioms reduceEight
end Deletion.Digit
