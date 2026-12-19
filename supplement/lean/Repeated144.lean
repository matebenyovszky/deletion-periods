import Parity144
namespace Deletion.Digit
set_option autoImplicit false
open Finset

/-- The deletion in Bad still allows arbitrary reassignment. -/
def Repeated144 : Prop :=
  ∀ D ∈ (divisors 144).powerset, D.card = 10 → D.lcm id = 144 →
    passes 144 D → 2 ∈ D → ¬ Pin.Base D →
    ((3 ∈ D ∧ 6 ∈ D) ∨ (9 ∈ D ∧ 18 ∈ D)) → ¬ Bad 144 D

theorem repeatedThreshold :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔ Repeated144 := by
  constructor
  · intro test D hd sz _ _ _ _ _ bad
    have sub := mem_powerset.mp hd
    have g : Good D := fun _ h => (mem_filter.mp (sub h)).2.1
    obtain ⟨mi,red⟩ := restore bad (by decide) (fun _ hm => (mem_filter.mp (sub hm)).2.2)
    exact (test D g sz.le mi).2.2 red
  · intro test
    apply finalOne.mpr
    intro D hd sz lc _ p _ bad
    have sub := mem_powerset.mp hd
    obtain ⟨mi,red⟩ := restore bad (by decide) (fun _ hm => (mem_filter.mp (sub hm)).2.2)
    have rep := duplicate144 mi red sub sz.le
    have nb := Pin.noBase144 sub sz mi
    obtain ⟨a,ma⟩ := mi
    exact test D hd sz lc p (Tree.needTwo144 sub sz.le ma.1) nb rep bad

#print axioms repeatedThreshold
end Deletion.Digit
