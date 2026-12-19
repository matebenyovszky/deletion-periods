import OddSpectrumGrid
import OddSpectrumBits
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {a x y z b i j : ℕ} {S T U V : Finset ℕ}

def flipLevels (a : ℕ) (T : Finset ℕ) := T.image (fun i => a-1-i)
def levels (a x y : ℕ) (U : Finset ℕ) :=
  insert (a-1-x) (insert (a-1-y) (flipLevels a U))

lemma flipTwice (sub : T ⊆ range a) : flipLevels a (flipLevels a T) = T := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (sub hk)
    rwa [show a-1-(a-1-k) = k by omega]
  · intro hi
    have := mem_range.mp (sub hi)
    exact mem_image.mpr ⟨a-1-i,mem_image.mpr ⟨i,hi,rfl⟩,by omega⟩

lemma takeFirst (pos : 0 < S.card) :
    ∃ i T, S = insert i T ∧ i ∉ T ∧ ∀ j ∈ T, i < j := by
  have ne := card_pos.mp pos
  let i := S.min' ne
  refine ⟨i,S.erase i,(insert_erase (min'_mem _ ne)).symm,notMem_erase _ _,?_⟩
  intro j hj
  obtain ⟨neq,mem⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (min'_le _ j mem) (Ne.symm neq)

theorem splitLevels (p : S ∈ params 3 a) :
    ∃ x y U, y < x ∧ x < a ∧ U ⊆ range y ∧ S = levels a x y U := by
  obtain ⟨sub,sz⟩ := mem_filter.mp p
  have sa := mem_powerset.mp sub
  obtain ⟨i,T,rfl,ni,fi⟩ := takeFirst (S:=S) (by omega)
  rw [card_insert_of_notMem ni] at sz
  obtain ⟨j,V,rfl,_,fj⟩ := takeFirst (S:=T) (by omega)
  have ij := fi j (mem_insert_self _ _)
  have ja := mem_range.mp (sa (mem_insert_of_mem (mem_insert_self j V)))
  have va : V ⊆ range a := fun k hk => sa (mem_insert_of_mem (mem_insert_of_mem hk))
  refine ⟨a-1-i,a-1-j,flipLevels a V,by omega,by omega,?_,?_⟩
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have := fj l hl
    have := mem_range.mp (va hl)
    exact mem_range.mpr (by omega)
  · rw [levels,flipTwice va,show a-1-(a-1-i) = i by omega,show a-1-(a-1-j) = j by omega]

lemma levelsFacts (lt : y < x) (hi : x < a) (sub : U ⊆ range y) :
    levels a x y U ∈ params 3 a ∧ late 3 (levels a x y U) = flipLevels a U ∧
      earlyRows 3 (levels a x y U) = {a-1-x,a-1-y} := by
  let T := flipLevels a U
  have order (k : ℕ) (hk : k ∈ T) : a-1-y < k ∧ k < a := by
    obtain ⟨i,mem,rfl⟩ := mem_image.mp hk
    have := mem_range.mp (sub mem)
    omega
  have nj : a-1-y ∉ T := fun h => (lt_irrefl _) (order _ h).1
  have ni : a-1-x ∉ insert (a-1-y) T := by
    rw [mem_insert]
    rintro (eq|mem)
    · omega
    · have := order _ mem
      omega
  have size : (levels a x y U).card = T.card + 1 + 1 := by
    rw [levels,card_insert_of_notMem ni,card_insert_of_notMem nj]
  have many : 3-1 ≤ (levels a x y U).card := by omega
  have lateEq : T = late 3 (levels a x y U) := by
    apply eq_of_subset_of_card_le
    · intro k hk
      have := order _ hk
      refine mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hk),?_⟩
      have inc : ({a-1-x,a-1-y} : Finset ℕ) ⊆ levels a x y U ∩ range k := by
        intro i mem
        simp only [mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl
        · exact mem_inter.mpr ⟨mem_insert_self _ _,mem_range.mpr (by omega)⟩
        · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),mem_range.mpr (by omega)⟩
      have val := card_le_card inc
      rw [card_pair (by omega : a-1-x ≠ a-1-y)] at val
      exact val
    · have := lateCard many
      omega
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,many⟩,lateEq.symm,?_⟩
  · intro k hk
    simp only [levels,mem_insert] at hk
    rcases hk with rfl|rfl|hk
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (order k hk).2
  · rw [earlyRows,← lateEq]
    ext k
    simp only [levels,mem_sdiff,mem_insert,mem_singleton]
    change (k = a-1-x ∨ k = a-1-y ∨ k ∈ T) ∧ k ∉ T ↔ _
    have nx : a-1-x ∉ T := fun h => ni (mem_insert_of_mem h)
    grind

#print axioms flipTwice
#print axioms takeFirst
#print axioms splitLevels
#print axioms levelsFacts
end Deletion.Extremal
