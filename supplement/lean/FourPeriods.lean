import PeriodBound
import GridCover

namespace Deletion.Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open Finset

def fourPeriods : Finset ℕ := {12,24,36,48}

theorem screenSeven : ∀ i : Fin 65, 0 < i.val →
    F i.val + 1 ≤ 7 → F i.val + 1 ≤ (divisors i.val).card → i.val ∈ fourPeriods := by
  decide +kernel

theorem seven {D : Finset ℕ} (g : Good D) (mi : MIN D) (small : D.card ≤ 7) :
    D.lcm id ∈ fourPeriods ∧ D ⊆ divisors (D.lcm id) ∧ F (D.lcm id) + 1 ≤ D.card := by
  have pos := Nat.pos_of_ne_zero (nonzero g)
  have sub : D ⊆ divisors (D.lcm id) := by
    intro m hm
    have d : m ∣ D.lcm id := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d)),g _ hm,d⟩
  have b := jenkinSimpson g mi
  have le : D.lcm id ≤ 64 := (periodBound (nonzero g)).trans
    (Nat.pow_le_pow_right (by decide) (by omega : F (D.lcm id) ≤ 6))
  exact ⟨screenSeven ⟨D.lcm id,by omega⟩ pos (b.trans small) (b.trans (card_le_card sub)),sub,b⟩

def factors (n : ℕ) := (range (n+1)).filter fun m => 0 < m ∧ m ∣ n
def allowed (N A : ℕ) (H : Finset ℕ) :=
  divisors N \ splitRows A H.card H

/-- A necessary obstruction independent of all residue assignments.
Even the largest possible input avoiding the output rows is too small
or cannot cover the fibre over the distinguished row. -/
def testSeven (N : ℕ) : Prop :=
  ∀ e ∈ divisors N, 1 < N/e →
    ∀ A ∈ factors e, ∀ H ∈ (factors (e/A)).powerset,
    1 < H.card → Nat.Coprime H.card (e/A) → ¬ Nat.Coprime H.card (N/e) →
    let S := allowed N A H
    S.card < F N + 1 ∨ (∑ m ∈ S, if m ∣ e then 0 else (N/e) / GridCover.period e m) < N/e

instance (N : ℕ) : Decidable (testSeven N) := by unfold testSeven; infer_instance

theorem test12 : testSeven 12 := by decide +kernel
theorem test24 : testSeven 24 := by decide +kernel
theorem test36 : testSeven 36 := by decide +kernel
theorem test48 : testSeven 48 := by decide +kernel

theorem allFour {N : ℕ} (h : N ∈ fourPeriods) : testSeven N := by
  simp only [fourPeriods,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact test12
  · exact test24
  · exact test36
  · exact test48

#print axioms seven
#print axioms allFour
end Deletion.Digit
