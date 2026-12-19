import AuditTen144
namespace Deletion.AuditData
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 2600000
def piece (N : ℕ) (cuts : List ℕ) (pool chosen : Finset ℕ) : Prop :=
  ∀ T ∈ powersetCard (10-chosen.card) pool, critical N cuts (T ∪ chosen) →
    (if N = 120 then tested N (T ∪ chosen) else fast N (T ∪ chosen))
instance (N : ℕ) (cuts : List ℕ) (pool chosen : Finset ℕ) :
    Decidable (piece N cuts pool chosen) := by
  unfold piece
  infer_instance

theorem pieces (N : ℕ) (cuts : List ℕ) (pivots : Finset ℕ)
    (pos : 0 < N) (wt : F N = 9) (valid : Valid N 1)
    (ok : ∀ m ∈ divisors N, Valid N m)
    (v : ∀ e ∈ cuts, 0 < e ∧ e ∣ N ∧ 1 < N/e)
    (check : ∀ B ∈ pivots.powerset, piece N cuts (divisors N \ pivots) B) :
    AtPeriod N := by
  apply runTrial N cuts pos valid ok v
  intro k hk lo D sub h
  obtain ⟨inc,sz⟩ := mem_powersetCard.mp sub
  have up := mem_range.mp hk
  let B := D ∩ pivots
  have bs : B ⊆ D := inter_subset_left
  have eq : D \ pivots = D \ B := by ext; simp [B]
  have comb : D \ pivots ∪ B = D := by rw [eq,sdiff_union_of_subset bs]
  have subT : D \ pivots ∈ powersetCard (10-B.card) (divisors N \ pivots) := by
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff inc (Subset.refl _),?_⟩
    rw [eq,card_sdiff_of_subset bs];omega
  have t := check B (mem_powerset.mpr inter_subset_right) _ subT
  rw [comb] at t
  specialize t h
  split at t
  · exact t
  exact fastImplies t

def pivot120 : Finset ℕ := {5,15,30}
def pivot288 : Finset ℕ := {9,16,24}
def cuts120 : List ℕ := [1,24,60,2,12,6,3,4,8,30]
def cuts288 : List ℕ := [1,144,96,2,72,36,4,18,32,8,6,24,16,12,9]
#print axioms pieces
end Deletion.AuditData
