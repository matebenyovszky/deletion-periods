import BinaryRigid
import Mathlib.Data.Finset.Powerset

namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- S records mixed levels strictly below a. A pure row can be
omitted exactly at a mixed level with n-1 earlier mixed levels. -/
def family (n a : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (insert a S).image (fun j => n*2^j) ∪
  ((range (a+1)).filter (fun j => 0 < j ∧
    (j ∉ S ∨ (S ∩ range j).card < n-1))).image (fun j => 2^j)

def params (n a : ℕ) := (range a).powerset.filter (fun S => n-1 ≤ S.card)
def candidates (n a : ℕ) := (params n a).image (family n a)
variable {n a i : ℕ} {S T : Finset ℕ}

theorem mixed (hn : 1 < n) (odd : Odd n) :
    n*2^i ∈ family n a S ↔ i = a ∨ i ∈ S := by
  constructor
  · intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨j,hj,e⟩ := mem_image.mp hm
      have eq := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (Nat.mul_left_cancel (by omega : 0 < n) e)
      subst j
      exact mem_insert.mp hj
    · obtain ⟨j,_,e⟩ := mem_image.mp hm
      have d : n ∣ 2^j := ⟨_,e⟩
      exact (hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd d)).elim
  · intro hi
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_insert.mpr hi,rfl⟩))

theorem recover (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a) :
    (range a).filter (fun j => n*2^j ∈ family n a S) = S := by
  ext i
  rw [mem_filter,mem_range,mixed hn odd]
  constructor
  · rintro ⟨lt,h⟩
    exact h.resolve_left lt.ne
  · intro h
    exact ⟨mem_range.mp (sub h),Or.inr h⟩

theorem countParams (hn : 1 < n) (odd : Odd n) :
    (candidates n a).card = (params n a).card := by
  apply card_image_of_injOn
  intro S hs T ht eq
  have subS := mem_powerset.mp (mem_filter.mp hs).1
  have subT := mem_powerset.mp (mem_filter.mp ht).1
  have left := recover hn odd subS
  rw [eq,recover hn odd subT] at left
  exact left.symm

theorem countThree (a : ℕ) :
    (candidates 3 a).card + (a+1) = 2^a := by
  rw [countParams (by decide : 1 < 3) (by decide : Odd 3)]
  have split := card_filter_add_card_filter_not (s:=(range a).powerset)
    (fun S => 3-1 ≤ S.card)
  have small : ((range a).powerset.filter fun S => ¬ 3-1 ≤ S.card) =
      powersetCard 0 (range a) ∪ powersetCard 1 (range a) := by
    ext S
    simp only [mem_filter,mem_powerset,mem_union,mem_powersetCard]
    by_cases h : S ⊆ range a
    · simp only [h,true_and]; omega
    · simp [h]
  have dis : Disjoint (powersetCard 0 (range a)) (powersetCard 1 (range a)) := by
    intro W l r
    intro S h
    have := (mem_powersetCard.mp (l h)).2
    have := (mem_powersetCard.mp (r h)).2
    omega
  rw [small,card_union_of_disjoint dis,card_powersetCard,card_powersetCard,card_powerset,
    card_range,Nat.choose_zero_right,Nat.choose_one_right,Nat.add_comm 1 a] at split
  exact split

theorem candidateCount (k : ℕ) (hk : 5 ≤ k) :
    (candidates 3 (k-3)).card = 2^(k-3) + 2 - k := by
  have h := countThree (k-3)
  omega

#print axioms recover
#print axioms countParams
#print axioms countThree
#print axioms candidateCount
end Deletion.Extremal
