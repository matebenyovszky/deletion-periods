import ExtremalMinimal
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {n a : ℕ} {S : Finset ℕ}

def late (n : ℕ) (S : Finset ℕ) := S.filter fun i => n-1 ≤ rank S i

theorem lateCard (many : n-1 ≤ S.card) : (late n S).card + (n-1) = S.card := by
  let early := S.filter fun i => ¬ n-1 ≤ rank S i
  have eq : early.image (rank S) = range (n-1) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hj).2)
    · intro hi
      obtain ⟨j,hj,e⟩ := rankExists S ((mem_range.mp hi).trans_le many)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [e];exact (mem_range.mp hi).not_ge⟩,e⟩
  have sz := congrArg Finset.card eq
  rw [card_range,card_image_of_injOn (fun _ hx _ hy e =>
    rankInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 e)] at sz
  rw [← sz]
  exact card_filter_add_card_filter_not _

lemma lateSub (hn : 1 < n) (sub : S ⊆ range a) :
    late n S ⊆ (range (a+1)).erase 0 := by
  intro i hi
  obtain ⟨mem,large⟩ := mem_filter.mp hi
  have pos : i ≠ 0 := by
    rintro rfl
    simp [rank] at large
    omega
  exact mem_erase.mpr ⟨pos,range_mono (Nat.le_succ a) (sub mem)⟩

theorem splitFamily :
    family n a S = (insert a S).image (fun j => n*2^j) ∪
      (((range (a+1)).erase 0) \ late n S).image (fun j => 2^j) := by
  have eq : ((range (a+1)).filter (fun j => 0 < j ∧
      (j ∉ S ∨ (S ∩ range j).card < n-1))) = (range (a+1)).erase 0 \ late n S := by
    ext i
    simp only [mem_filter,mem_erase,mem_sdiff,late,rank,mem_range]
    constructor
    · rintro ⟨le,pos,alt⟩
      refine ⟨⟨pos.ne',le⟩,?_⟩
      intro hh
      obtain ⟨mem,high⟩ := mem_filter.mp hh
      exact (alt.resolve_left (not_not.mpr mem)).not_ge high
    · rintro ⟨⟨ne,le⟩,no⟩
      refine ⟨le,Nat.pos_of_ne_zero ne,?_⟩
      by_cases h : i ∈ S
      · exact Or.inr (lt_of_not_ge (fun ge => no (mem_filter.mpr ⟨h,ge⟩)))
      · exact Or.inl h
  rw [family,eq]

theorem familyCard (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : (family n a S).card = a+n := by
  have ne : a ∉ S := fun h => (lt_irrefl a) (mem_range.mp (sub h))
  have dj : Disjoint ((insert a S).image (fun j => n*2^j))
      ((((range (a+1)).erase 0) \ late n S).image (fun j => 2^j)) := by
    refine disjoint_left.mpr ?_
    intro m hm ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    obtain ⟨i,_,e⟩ := mem_image.mp hm
    exact hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd ⟨_,e.symm⟩)
  have f : Function.Injective (fun j : ℕ => n*2^j) := fun _ _ e =>
    (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (Nat.mul_left_cancel (by omega : 0 < n) e)
  rw [splitFamily,card_union_of_disjoint dj,card_image_of_injective _ f,
    card_image_of_injective _ (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))),
    card_insert_of_notMem ne,card_sdiff_of_subset (lateSub hn sub),
    card_erase_of_mem (mem_range.mpr (by omega : 0 < a+1)),card_range]
  have low := lateCard many
  have le := card_le_card sub
  rw [card_range] at le
  omega

#print axioms lateCard
#print axioms familyCard
end Deletion.Extremal


