import OddCoordinates
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {a n i : ℕ} {S : Finset ℕ} {r s : ℕ → ℤ} {x y z w : ℤ}

lemma aligned (e : Same a x y) (le : i ≤ a)
    (u : Same (i-1) x z) (v : Same (i-1) y w)
    (status : Same i x z ↔ Same i y w) : Same i z w := by
  have b := e.down le
  by_cases h : Same i x z
  · exact Int.ModEq.trans (Int.ModEq.symm h) (Int.ModEq.trans b (status.mp h))
  exact sameHalf u (Int.ModEq.trans (e.down (by omega)) v) h
    (fun t => h (status.mpr (Int.ModEq.trans (Int.ModEq.symm b) t)))

def Match (D : Finset ℕ) (r s : ℕ → ℤ) := ∀ m ∈ D, Hits s m (r m)

theorem coordinates (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (pr : Private (family n a S) r) (ps : Private (family n a S) s) :
    Match (family n a S) r s ↔ Same a (r (n*2^a)) (s (n*2^a)) ∧
      ∀ i ∈ indices n a S, label n r i = label n s i := by
  have top := (mixed (a:=a) (S:=S) (i:=a) hn odd).mpr (Or.inl rfl)
  constructor
  · intro h
    refine ⟨Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ n)) (h _ top),?_⟩
    intro i hi
    have mem : n*2^i ∈ family n a S := by
      exact (mixed hn odd).mpr ((mem_insert.mp hi).imp_right (fun v => (mem_sdiff.mp v).1))
    exact tagRow (h _ mem)
  · rintro ⟨eq,lab⟩ m hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have tagEq : label n r i = label n s i := by
        by_cases it : i ∈ late n S
        · rw [lateLabel hn odd sub pr it,lateLabel hn odd sub ps it]
          exact lab _ (mem_insert_self _ _)
        apply lab
        exact mem_insert.mpr ((mem_insert.mp hi).imp_right (fun t => mem_sdiff.mpr ⟨t,it⟩))
      apply hitMixed hn odd (show Hits s (n*2^i) (s (n*2^i)) from Int.ModEq.refl _)
        _ tagEq.symm
      apply Int.ModEq.symm
      rcases mem_insert.mp hi with rfl|mem
      · exact eq
      obtain ⟨b,be⟩ := mixCoord hn odd sub pr mem
      obtain ⟨c,ce⟩ := mixCoord hn odd sub ps mem
      exact aligned eq (mem_range.mp (sub mem)).le b c (be.trans ce.symm)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
      have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
      have t : 2^i ∈ family n a S := mem_union.mpr (Or.inr (mem_image.mpr ⟨i,hi,rfl⟩))
      obtain ⟨b,be⟩ := pureCoord hn odd sub pr le t
      obtain ⟨c,ce⟩ := pureCoord hn odd sub ps le t
      exact aligned eq le b c (iff_of_false be ce)
#print axioms coordinates
end Deletion.Extremal.TwoShapes
