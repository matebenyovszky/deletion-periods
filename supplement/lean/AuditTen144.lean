import AuditNine144
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def fast (N : ℕ) (D : Finset ℕ) : Prop :=
  let ms := (List.range (N+1)).filter (fun m => decide (m ∈ D))
  ruleOut N ms 1 (2^N-1) [] = true ∨ D ∈ starts ∨
    certify N 1 2 ms 1 (2^N-1) [] = true

instance (N : ℕ) (D : Finset ℕ) : Decidable (fast N D) := by
  unfold fast
  dsimp only
  infer_instance

lemma fastImplies {N : ℕ} {D : Finset ℕ} (h : fast N D) : tested N D := by
  rcases h with no|mem|sat
  · exact Or.inr (Or.inl no)
  · exact Or.inr (Or.inr mem)
  · exact Or.inl sat

theorem ten144 : ∀ D ∈ powersetCard 10 (divisors 144),
    critical 144 cuts144 D → fast 144 D := by decide +kernel

theorem done144 : AtPeriod 144 := by
  apply runTrial 144 cuts144 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k hk lo D sub crit
  have wt : Digit.F 144 = 8 := by decide +kernel
  have := mem_range.mp hk
  rcases (show k=9 ∨ k=10 by omega) with rfl|rfl
  · exact nine144 D sub crit
  exact fastImplies (ten144 D sub crit)
#print axioms ten144
#print axioms done144
end Deletion.AuditData
