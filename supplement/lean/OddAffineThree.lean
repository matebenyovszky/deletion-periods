import OddTranslations
import ExtremalCount
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {a : ℕ} {S D : Finset ℕ} {r s u : ℕ → ℤ}

lemma Translates.join (h : Translates D r u) (k : Translates D s u) :
    Translates D r s := by
  obtain ⟨t,h⟩ := h
  obtain ⟨v,k⟩ := k
  refine ⟨t-v,?_⟩
  intro m hm
  have eq := Int.ModEq.add_right (-v) (Int.ModEq.trans (h _ hm) (Int.ModEq.symm (k _ hm)))
  change r m + t + -v ≡ s m + v + -v [ZMOD (m:ℤ)] at eq
  rw [add_neg_cancel_right,add_assoc,← sub_eq_add_neg] at eq
  exact eq

lemma reflectCover (cov : Covers D r) : Covers D (fun m => -r m) := by
  intro x
  obtain ⟨m,hm,h⟩ := cov (-x)
  have e := Int.ModEq.neg h
  rw [neg_neg] at e
  exact ⟨m,hm,e⟩

lemma separate (sub : S ⊆ range a) (many : 2 ≤ S.card)
    (cov : Covers (family 3 a S) r) :
    ¬ Translates (family 3 a S) r (fun m => -r m) := by
  have hn := (by decide : 1 < (3:ℕ))
  have odd := (by decide : Odd 3)
  have pr := coverPrivate hn odd sub many cov
  have all := (permutation hn odd sub many pr).2
  rintro ⟨t,h⟩
  have forced (l : ℕ) (hl : l < 3) : (l:ℤ) + t ≡ -(l:ℤ) [ZMOD 3] := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (show l ∈ (indices 3 a S).image (label 3 r) by
      rw [all];exact mem_range.mpr hl)
    have mem : 3*2^i ∈ family 3 a S :=
      (mixed hn odd).mpr ((mem_insert.mp hi).imp_right (fun v => (mem_sdiff.mp v).1))
    have tagEq := (tagIff hn hl).mp eq
    have same := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right 3 (2^i))) (h _ mem)
    exact (Int.ModEq.add_right t tagEq.symm).trans (same.trans tagEq.neg)
  have z := forced 0 (by decide)
  have o := forced 1 (by decide)
  simp only [Int.ModEq,Nat.cast_zero,Nat.cast_one] at z o
  omega

theorem affineThree (sub : S ⊆ range a) (many : 2 ≤ S.card)
    (cr : Covers (family 3 a S) r) (cs : Covers (family 3 a S) s) :
    Translates (family 3 a S) r s ∨ Translates (family 3 a S) (fun m => -r m) s := by
  classical
  obtain ⟨R,size,rep⟩ := translations (by decide : 1 < (3:ℕ)) (by decide : Odd 3) sub many
  obtain ⟨u,hu,ru⟩ := rep.2.2 _ cr
  obtain ⟨v,hv,rv⟩ := rep.2.2 _ (reflectCover cr)
  obtain ⟨w,hw,sw⟩ := rep.2.2 _ cs
  have ne : u ≠ v := by
    rintro rfl
    exact separate sub many cr (ru.join rv)
  have eq : ({u,v} : Finset (ℕ → ℤ)) = R := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hu (singleton_subset_iff.mpr hv)
    · rw [card_pair ne,size];decide
  rw [← eq,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact Or.inl (ru.join sw)
  · exact Or.inr (rv.join sw)

#print axioms separate
#print axioms affineThree
end Deletion.Extremal.TwoShapes
