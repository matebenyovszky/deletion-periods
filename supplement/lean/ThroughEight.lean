import ThreePeriods
import SixObstruction
import NoTwo
import Dyadic
import Threshold

namespace Deletion
set_option autoImplicit false
open Finset

/-- No reducible MIN family has eight or fewer moduli. -/
theorem throughEight {D : Finset ℕ} (g : Good D) (mi : MIN D) (small : D.card ≤ 8) :
    IRR D := by
  refine ⟨g,mi.imp (fun _ ma => ma.1),?_⟩
  intro red
  rcases Digit.reduceEight g mi red small with ⟨sub,gt⟩|⟨a,b,c,d,e,f,h⟩|⟨lc,sub,gt⟩|sub
  · rw [fiveObstruction mi sub] at gt
    exact (by decide : ¬ 5 < Five.D.card) gt
  · exact sixObstruction mi a b c d e f h
  · exact gt.not_ge (dyadic16 mi sub (by rw [← lc];exact fun _ hm => dvd_lcm hm))
  · exact noTwo48 mi sub

namespace Digit
def remaining : Finset ℕ := {60,72,96,108,144,192}

/-- The reduced task excludes every strict superset of Five.D. -/
def Residual : Prop :=
  ∀ n ∈ remaining, ∀ D ∈ (divisors n).powerset,
    F n + 2 ≤ D.card → 9 ≤ D.card → D.card ≤ 10 → D.lcm id = n →
      ¬ Five.D ⊆ D → ¬ Bad n D

theorem residualThreshold :
    Residual ↔ ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D := by
  constructor
  · intro test D g le mi
    by_cases small : D.card ≤ 8
    · exact throughEight g mi small
    refine ⟨g,mi.imp (fun _ ma => ma.1),?_⟩
    intro red
    obtain ⟨mem,sub,b⟩ := periods g mi red le
    have ns : ¬ Five.D ⊆ D := by
      intro h
      exact small (by rw [fiveObstruction mi h];decide)
    have inc : D.lcm id ∈ remaining := by
      have count := card_le_card sub
      have cl : D.lcm id = 24 ∨ D.lcm id = 36 ∨ D.lcm id = 48 ∨ D.lcm id ∈ remaining := by
        simpa only [nine,remaining,mem_insert,mem_singleton] using mem
      rcases cl with h|h|h|h
      · rw [h,show (divisors 24).card = 7 by decide +kernel] at count
        omega
      · rw [h,show (divisors 36).card = 8 by decide +kernel] at count
        omega
      · rw [h] at sub
        have eq := eq_of_subset_of_card_le sub (by
          rw [show (divisors 48).card = 9 by decide +kernel]
          omega)
        exact (ns (by rw [eq];decide +kernel)).elim
      · exact h
    exact test _ inc _ (mem_powerset.mpr sub) b (by omega) le rfl ns
      (reduce mi red (Nat.pos_of_ne_zero (nonzero g)) (fun _ hm => dvd_lcm hm))
  · intro h n hn D sub b _ le eq _
    have inc : remaining ⊆ nine := by decide +kernel
    exact (threshold.mpr h) n (inc hn) D sub b le eq

#print axioms throughEight
#print axioms residualThreshold
end Digit
end Deletion
