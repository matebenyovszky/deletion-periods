import OddSaturated
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {a n i j : ℕ} {S : Finset ℕ} {r : ℕ → ℤ}

def indices (n a : ℕ) (S : Finset ℕ) := insert a (S \ late n S)
def label (n : ℕ) (r : ℕ → ℤ) (i : ℕ) := tag n (r (n*2^i))

lemma indicesSize (hn : 1 < n) (sub : S ⊆ range a) (many : n-1 ≤ S.card) :
    (indices n a S).card = n := by
  have out : a ∉ S \ late n S := fun h =>
    (lt_irrefl a) (mem_range.mp (sub (mem_sdiff.mp h).1))
  rw [indices,card_insert_of_notMem out,card_sdiff_of_subset
    (show late n S ⊆ S from filter_subset _ _)]
  have l := lateCard many
  omega

lemma earlier (sub : S ⊆ range a) (hi : i ∈ indices n a S) (hj : j ∈ indices n a S)
    (lt : i < j) : i ∈ S ∧ rank S i < n-1 := by
  have le : j ≤ a := by
    rcases mem_insert.mp hj with e|h
    · exact e.le
    · exact (mem_range.mp (sub (mem_sdiff.mp h).1)).le
  have mem := mem_sdiff.mp ((mem_insert.mp hi).resolve_left (by omega))
  exact ⟨mem.1,lt_of_not_ge (fun h => mem.2 (mem_filter.mpr ⟨mem.1,h⟩))⟩

lemma tagRow {x : ℤ} (h : Hits r (n*2^i) x) : tag n x = label n r i :=
  congrArg Int.toNat (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right n (2^i))) h)

lemma distinctEarlier (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r)
    (hi : i ∈ indices n a S) (hj : j ∈ indices n a S) (lt : i < j) :
    label n r i ≠ label n r j := by
  intro eq
  obtain ⟨mem,low⟩ := earlier sub hi hj lt
  have ilt := mem_range.mp (sub mem)
  have pure : i = 0 ∨ 2^i ∈ family n a S := by
    by_cases z : i = 0
    · exact Or.inl z
    exact Or.inr (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Or.inr low⟩,rfl⟩)))
  have im := (mixed (a:=a) hn odd).mpr (Or.inr mem)
  have jm : n*2^j ∈ family n a S := by
    apply (mixed hn odd).mpr
    exact (mem_insert.mp hj).imp_right (fun h => (mem_sdiff.mp h).1)
  obtain ⟨x,hx,hit,free⟩ := privateMixed hn odd pr im
  obtain ⟨y,hy,hitY,_⟩ := privateMixed hn odd pr jm
  have b := (strip hn odd pr ilt.le).afterPure hn odd pr pure x y hx (hy.down lt.le)
    free (hy i lt).1
  exact (hy i lt).2 im (hitMixed hn odd hit b
    ((tagRow hit).trans (eq.trans (tagRow hitY).symm)))

theorem permutation (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (pr : Private (family n a S) r) :
    Set.InjOn (label n r) ↑(indices n a S) ∧ (indices n a S).image (label n r) = range n := by
  have inj : Set.InjOn (label n r) ↑(indices n a S) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with l|e|l
    · exact (distinctEarlier hn odd sub pr hi hj l eq).elim
    · exact e
    · exact (distinctEarlier hn odd sub pr hj hi l eq.symm).elim
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact mem_range.mpr (tagLT hn _)
  · rw [card_range,card_image_of_injOn inj,indicesSize hn sub many]

theorem lateLabel (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r) (hi : i ∈ late n S) : label n r i = label n r a := by
  obtain ⟨mem,high⟩ := mem_filter.mp hi
  have lt := mem_range.mp (sub mem)
  obtain ⟨x,hx,hit,_⟩ := privateMixed hn odd pr ((mixed hn odd).mpr (Or.inr mem))
  obtain ⟨y,hy,hitY,_⟩ := privateMixed hn odd pr
    ((mixed (i:=a) hn odd).mpr (Or.inl rfl))
  exact (tagRow hit).symm.trans (((strip hn odd pr lt.le).lastTag high x y hx
    (hy.down lt.le)).trans (tagRow hitY))
#print axioms permutation
#print axioms lateLabel
end Deletion.Extremal.TwoShapes
