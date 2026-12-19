import RhoEmbed
import AuditTrial
namespace Deletion.Rho
open Finset AuditData Digit
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def pass (N : ℕ) (D : Finset ℕ) : Prop :=
  let ms := (List.range (N+1)).filter (fun m => decide (m ∈ D))
  D ∈ six ∨ ruleOut N ms 1 (2^N-1) [] = true
instance (N : ℕ) (D : Finset ℕ) : Decidable (pass N D) := by
  unfold pass
  dsimp only
  infer_instance

def step (N : ℕ) : Prop :=
  (∀ m ∈ divisors N, Valid N m) ∧
  ∀ V ∈ starts, V.card = 10 → V.lcm id = N →
    ∀ m ∈ divisors N, m ∉ V → pass N (insert m V)
instance (N : ℕ) : Decidable (step N) := by unfold step; infer_instance

theorem passed {N : ℕ} {D : Finset ℕ} (pos : 0 < N)
    (ok : ∀ m ∈ divisors N, Valid N m)
    (ss : D ⊆ divisors N) (mi : MIN D) (test : pass N D) : D ∈ six := by
  let ms := (List.range (N+1)).filter (fun m => decide (m ∈ D))
  have good : ∀ m ∈ ms, Valid N m := fun m hm => ok m (ss (of_decide_eq_true (List.mem_filter.mp hm).2))
  have nd : ms.Nodup := (List.nodup_range).filter _
  have eq : ms.toFinset = D := by
    ext i
    rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_range.mpr (mem_range.mp (mem_filter.mp (ss h)).1),h⟩⟩
  rcases test with mem|bad
  · exact mem
  · have no := noMin ms N pos nd good bad
    rw [eq] at no
    contradiction

theorem possible : ∀ V ∈ starts, V.card = 10 →
    V.lcm id = 120 ∨ V.lcm id = 144 ∨ V.lcm id = 216 ∨ V.lcm id = 288 := by decide +kernel

theorem sixOnly (cat : Complete 10 starts) (p : step 120) (q : step 144)
    (r : step 216) (s : step 288) {D : Finset ℕ} (g : Good D) (mi : MIN D)
    (sz : D.card = 11) (red : Reducible D) : D ∈ six := by
  obtain ⟨m,hm,vm⟩ := singleEleven g mi red sz.le
  let V := D.erase m
  have sub : V ⊂ D := erase_ssubset hm
  have size : V.card = 10 := by unfold V; rw [card_erase_of_mem hm,sz]
  obtain ⟨a,ma⟩ := mi
  have mem := cat V (fun n hn => g n (sub.1 hn)) size.le vm ⟨a,restrict ma sub.1,incomplete ma sub⟩
  have test : step (V.lcm id) := by rcases possible _ mem size with h|h|h|h <;> rw [h] <;> assumption
  have pos : 0 < V.lcm id := Nat.pos_of_ne_zero (nonzero (fun n hn => g n (sub.1 hn) : Good V))
  have ds : D ⊆ divisors (V.lcm id) := by
    have per := lastPeriod (D:=D) ⟨a,ma⟩ m (V.lcm id)
      (fun t ht ne => dvd_lcm (mem_erase.mpr ⟨ne,ht⟩))
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos (per t ht))),g t ht,per t ht⟩
  have check := test.2 V mem size rfl m (ds hm) (notMem_erase _ _)
  rw [show insert m V = D from insert_erase hm] at check
  exact passed pos test.1 ds ⟨a,ma⟩ check
#print axioms possible
#print axioms sixOnly
end Deletion.Rho

