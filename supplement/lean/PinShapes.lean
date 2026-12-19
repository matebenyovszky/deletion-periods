import PinClear

namespace Deletion.Digit
set_option autoImplicit false
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def U : Finset ℕ := {2,3,4,6,8,9,12,18,24,36,72}
private def V : Finset ℕ := {2,3,4,6,9,12,18,27,36,54,108}
def smallFour : Finset ℕ := {3,4,6,12}

private instance (D : Finset ℕ) : Decidable (Pin.Clear D) := by
  unfold Pin.Clear Pin.Base
  infer_instance

/-- Nine rows of period 72 leave only two types of omissions. -/
theorem nineShape {D : Finset ℕ} (sub : D ⊆ divisors 72) (sz : D.card = 9)
    (mi : MIN D) : 2 ∉ D ∨ divisors 72 \ D ⊆ smallFour := by
  have en : divisors 72 = U := by decide +kernel
  rw [en] at sub ⊢
  have cnt : (U \ D).card = 2 := by
    rw [card_sdiff_of_subset sub,sz]; decide +kernel
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp cnt
  have both : ({i,j} : Finset ℕ) ⊆ U := e ▸ sdiff_subset
  have eq : D = U \ {i,j} := by rw [← e,Finset.sdiff_sdiff_eq_self sub]
  have clear := Pin.clearOfMin mi (by omega)
  have no : ¬ Five.D ⊆ D := by
    intro h
    rw [fiveObstruction mi h] at sz
    revert sz
    decide +kernel
  rw [eq] at clear no
  have test : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ Five.D ⊆ U \ {a,b} → Pin.Clear (U \ {a,b}) →
      2 ∉ U \ {a,b} ∨ ({a,b} : Finset ℕ) ⊆ smallFour := by decide +kernel
  rw [e]
  apply Or.imp (fun h => by rw [eq]; exact h) id
  exact test i (both (by simp)) j (both (by simp)) ne no clear

theorem tenShape {n : ℕ} {D : Finset ℕ} (hn : n = 72 ∨ n = 108)
    (sub : D ⊆ divisors n) (sz : D.card = 10) (mi : MIN D) :
    D = (divisors n).erase 2 := by
  have num : (divisors n).card = 11 := by rcases hn with rfl|rfl <;> decide +kernel
  have cnt : (divisors n \ D).card = 1 := by rw [card_sdiff_of_subset sub,num,sz]
  obtain ⟨i,e⟩ := card_eq_one.mp cnt
  have hi : i ∈ divisors n := (mem_sdiff.mp (show i ∈ divisors n \ D by rw [e];simp)).1
  have eq : D = (divisors n).erase i := by
    rw [← sdiff_singleton_eq_erase,← e,Finset.sdiff_sdiff_eq_self sub]
  have clear := Pin.clearOfMin mi (by omega)
  have no : ¬ Five.D ⊆ D := by
    intro h
    rw [fiveObstruction mi h] at sz
    revert sz
    decide +kernel
  rw [eq] at clear no
  have test : ∀ a ∈ divisors n, ¬ Five.D ⊆ (divisors n).erase a → Pin.Clear ((divisors n).erase a) → a = 2 := by
    rcases hn with rfl|rfl
    · rw [show divisors 72 = U by decide +kernel]; decide +kernel
    · rw [show divisors 108 = V by decide +kernel]; decide +kernel
  rwa [test i hi no clear] at eq

#print axioms nineShape
#print axioms tenShape
end Deletion.Digit
