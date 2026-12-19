import OddClassification
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {n a : ℕ} {D : Finset ℕ}

/-- The exact number of different modulus sets, without quotienting by
doubling. The exponent and odd part are both fixed. -/
theorem count (hn : 1 < n) (odd : Odd n) (a : ℕ) :
    (candidates n a).card = ∑ t ∈ Ico (n-1) (a+1), a.choose t := by
  rw [countParams hn odd]
  have eq : params n a = (Ico (n-1) (a+1)).biUnion (fun t => powersetCard t (range a)) := by
    ext S
    constructor
    · intro hs
      obtain ⟨inc,lo⟩ := mem_filter.mp hs
      have sub := mem_powerset.mp inc
      have le := card_le_card sub
      rw [card_range] at le
      exact mem_biUnion.mpr ⟨S.card,mem_Ico.mpr ⟨lo,by omega⟩,mem_powersetCard.mpr ⟨sub,rfl⟩⟩
    · intro hs
      obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hs
      obtain ⟨inc,eq⟩ := mem_powersetCard.mp mem
      exact mem_filter.mpr ⟨mem_powerset.mpr inc,eq.symm ▸ (mem_Ico.mp ht).1⟩
  rw [eq,card_biUnion]
  · simp only [card_powersetCard,card_range]
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro S h1 h2
    exact ne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)

theorem existsIff (hn : 1 < n) (odd : Odd n) (a : ℕ) :
    (∃ D, Allowed D n ∧ Good D ∧ MIN D ∧ D.lcm id = n*2^a) ↔ n-1 ≤ a := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨S,hs,_⟩ := mem_image.mp ((exactFamilies hn odd).mpr h)
    obtain ⟨sub,lo⟩ := mem_filter.mp hs
    have le := card_le_card (mem_powerset.mp sub)
    rw [card_range] at le
    exact lo.trans le
  · intro lo
    exact ⟨family n a (range a),(exactFamilies hn odd).mp
      (mem_image.mpr ⟨range a,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
        by rw [card_range]; exact lo⟩,rfl⟩)⟩

theorem enumerate (hn : 1 < n) (odd : Odd n) (a : ℕ) :
    ∃ C : Finset (Finset ℕ), C.card = (∑ t ∈ Ico (n-1) (a+1), a.choose t) ∧
      ∀ D, D ∈ C ↔ Allowed D n ∧ IRR D ∧ D.lcm id = n*2^a := by
  refine ⟨candidates n a,count hn odd a,?_⟩
  intro D
  rw [exactFamilies hn odd]
  constructor
  · rintro ⟨u,g,mi,lc⟩
    exact ⟨u,(rigidity hn odd u g mi lc).2,lc⟩
  · rintro ⟨u,h,lc⟩
    exact ⟨u,h.1,h.minimal,lc⟩

#print axioms count
#print axioms existsIff
#print axioms enumerate
end Deletion.Extremal.TwoShapes
