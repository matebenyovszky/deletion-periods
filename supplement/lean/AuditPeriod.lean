import OddSaturated
import AuditPeriodScreen
import ScalarFinite
import AuditRemaining35
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem noShortDirect {D : Finset ℕ}
    (good : Good D) (size : D.card ≤ 10) (mi : MIN D) : ¬ Reducible D :=
  (Digit.Scalar.exclusion D good size mi).2.2

theorem candidatePeriods {D : Finset ℕ} (g : Good D) (small : D.card ≤ 10)
    (mi : MIN D) (inc : ∃ r, Private D r ∧ ¬ Covers D r) :
    D.lcm id ∈ AuditData.periods ∧ D ⊆ divisors (D.lcm id) ∧ F (D.lcm id)+1 ≤ D.card := by
  let N := D.lcm id
  have pos : 0 < N := Nat.pos_of_ne_zero (nonzero g)
  have ss : D ⊆ divisors N := by
    intro m hm
    have d : m ∣ N := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos d)),g _ hm,d⟩
  have wt : F N + 1 ≤ D.card := jenkinSimpson g mi
  have bound : N ≤ 512 := (periodBound pos.ne').trans
    (Nat.pow_le_pow_right (by decide) (by omega : F N ≤ 9))
  refine ⟨?_,ss,wt⟩
  obtain ⟨r,pr,no⟩ := inc
  have avoid (p a : ℕ) (hp : Nat.Prime p) (odd : Odd p) (dv : N ∣ p*2^a) : False := by
    apply no
    apply Extremal.TwoShapes.saturated hp.one_lt odd g _ mi pr
    intro m hm
    obtain ⟨i,_,e⟩ := BinaryTail.shape hp ((show m ∣ N from dvd_lcm hm).trans dv)
    exact ⟨i,e⟩
  rcases AuditData.screen ⟨N,by omega⟩ pos (wt.trans small) (wt.trans (card_le_card ss)) with h|h|h
  · exact h
  · exact (avoid 3 7 (by decide) (by decide) h).elim
  · exact (avoid 5 5 (by decide) (by decide) h).elim

def AtPeriod (N : ℕ) :=
  ∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D →
    (∃ r, Private D r ∧ ¬ Covers D r) → D.lcm id = N → D ∈ starts

theorem byPeriod (check : ∀ N ∈ AuditData.periods, AtPeriod N) : Complete 10 starts := by
  intro D g small mi inc
  exact check _ (candidatePeriods g small mi inc).1 D g small mi inc rfl

#print axioms noShortDirect
#print axioms candidatePeriods
#print axioms byPeriod
end Deletion.AuditData
