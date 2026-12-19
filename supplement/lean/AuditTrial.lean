import AuditPeriod
import AuditCertified
import Mathlib.Data.Finset.Sort
import Capacity
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 2600000

def tested (N : ℕ) (D : Finset ℕ) : Prop :=
  let ms := (List.range (N+1)).filter (fun m => decide (m ∈ D))
  certify N 1 2 ms 1 (2^N-1) [] = true ∨
    ruleOut N ms 1 (2^N-1) [] = true ∨ D ∈ starts

instance (N : ℕ) (D : Finset ℕ) : Decidable (tested N D) := by
  unfold tested
  dsimp only
  infer_instance

def critical (N : ℕ) (cuts : List ℕ) (D : Finset ℕ) : Prop :=
  D.lcm id = N ∧ ∀ e ∈ cuts, N/e ≤ ∑ m ∈ D, cap e (N/e) m
instance (N : ℕ) (cuts : List ℕ) (D : Finset ℕ) : Decidable (critical N cuts D) := by
  unfold critical
  infer_instance

def trial (N : ℕ) (cuts : List ℕ) : Prop :=
  ∀ k ∈ range 11, F N + 1 ≤ k → ∀ D ∈ powersetCard k (divisors N),
    critical N cuts D → tested N D
instance (N : ℕ) (cuts : List ℕ) : Decidable (trial N cuts) := by unfold trial; infer_instance

lemma finishTest {N : ℕ} (pos : 0 < N) (valid : Valid N 1)
    (ok : ∀ m ∈ divisors N, Valid N m) (D : Finset ℕ) (ss : D ⊆ divisors N)
    (mi : MIN D) (inc : ∃ r, Private D r ∧ ¬ Covers D r)
    (test : tested N D) : D ∈ starts := by
  let ms := (List.range (N+1)).filter (fun m => decide (m ∈ D))
  have good : ∀ m ∈ ms, Valid N m := fun m hm => ok m (ss (of_decide_eq_true (List.mem_filter.mp hm).2))
  have nd : ms.Nodup := (List.nodup_range).filter _
  have eq : ms.toFinset = D := by
    ext i
    rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_range.mpr (mem_range.mp (mem_filter.mp (ss h)).1),h⟩⟩
  rcases test with left|right|mem
  · have all := verified ms N 1 1 2 pos nd good valid left
    rw [eq] at all
    obtain ⟨r,pr,no⟩ := inc
    rcases all r pr no with e|⟨H,_,h⟩
    · contradiction
    have le : (H.image (fun i => i % (1^1))).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      simp [Nat.mod_one]
    omega
  · have no := noMin ms N pos nd good right
    rw [eq] at no
    contradiction
  · exact mem

lemma eligible {N : ℕ} {D : Finset ℕ} {cuts : List ℕ}
    (valid : ∀ e ∈ cuts, 0 < e ∧ e ∣ N ∧ 1 < N/e)
    (mi : MIN D) (eq : D.lcm id = N) : critical N cuts D := by
  refine ⟨eq,?_⟩
  intro e he
  obtain ⟨ep,dv,gt⟩ := valid e he
  exact capacityMin mi ep gt (eq.trans (Nat.mul_div_cancel' dv).symm)

theorem runTrial (N : ℕ) (cuts : List ℕ) (pos : 0 < N) (v : Valid N 1)
    (ok : ∀ m ∈ divisors N, Valid N m)
    (valid : ∀ e ∈ cuts, 0 < e ∧ e ∣ N ∧ 1 < N/e)
    (check : trial N cuts) : AtPeriod N := by
  intro D g small mi inc eq
  have h := (candidatePeriods g small mi inc).2
  rw [eq] at h
  exact finishTest pos v ok D h.1 mi inc (check D.card (mem_range.mpr (by omega)) h.2
    D (mem_powersetCard.mpr ⟨h.1,rfl⟩) (eligible valid mi eq))

#print axioms finishTest
#print axioms runTrial
end Deletion.AuditData
