import Capacity

namespace Deletion
set_option autoImplicit false
open Finset GridCover Block

/-- Among the divisors of 48 greater than 1, every covering set needs 2.
    The two rows 3 and 6 leave one whole fibre modulo 3 untouched. -/
theorem noTwo48 {D : Finset ℕ} (mi : MIN D)
    (sub : D ⊆ ({3,4,6,8,12,16,24,48} : Finset ℕ)) : False := by
  classical
  obtain ⟨a,cov,_⟩ := mi
  have ex : ∃ b : ℤ, ¬ b ≡ a 3 [ZMOD 3] ∧ ¬ b ≡ a 6 [ZMOD 3] := by
    by_contra! h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    unfold Int.ModEq at h0 h1 h2
    omega
  obtain ⟨b,h3,h6⟩ := ex
  let A : Finset ℕ := {4,8,12,16,24,48}
  let S (m : ℕ) := (range 16).filter fun i => Hits a m (shift 3 b i)
  have incl : range 16 ⊆ A.biUnion S := by
    intro i hi
    obtain ⟨m,hm,hit⟩ := cov (shift 3 b i)
    have ne3 : m ≠ 3 := by
      rintro rfl
      exact h3 ((stays (dvd_refl 3) b i).symm.trans hit)
    have ne6 : m ≠ 6 := by
      rintro rfl
      have hh := Int.ModEq.of_dvd (show (3:ℤ) ∣ (↑(6:ℕ):ℤ) by decide) hit
      exact h6 ((stays (dvd_refl 3) b i).symm.trans hh)
    have ma : m ∈ A := by
      have := sub hm
      simp only [A,mem_insert,mem_singleton] at this ⊢
      omega
    exact mem_biUnion.mpr ⟨m,ma,mem_filter.mpr ⟨hi,hit⟩⟩
  have all : ∀ m ∈ A, m ∣ 3*16 := by unfold A; decide +kernel
  have low : 16 ≤ ∑ m ∈ A, 16 / period 3 m := by
    calc
      16 = (range 16).card := (card_range _).symm
      _ ≤ (A.biUnion S).card := card_le_card incl
      _ ≤ ∑ m ∈ A, (S m).card := card_biUnion_le
      _ ≤ ∑ m ∈ A, 16 / period 3 m := by
        apply sum_le_sum
        intro m hm
        have pd := Digit.period_dvd (by decide : 0 < 3) (all m hm)
        have pp := Nat.pos_of_dvd_of_pos pd (by decide)
        apply le_trans _ (card_range (16 / period 3 m)).le
        apply card_le_card_of_injOn (fun i => i / period 3 m)
        · intro i hi
          apply mem_range.mpr
          rw [Nat.div_lt_iff_lt_mul pp,Nat.div_mul_cancel pd]
          exact mem_range.mp (mem_filter.mp hi).1
        · intro i hi j hj eq
          have rem : i % period 3 m = j % period 3 m :=
            fibre_hits (by decide) (mem_filter.mp hi).2 (mem_filter.mp hj).2
          change i / period 3 m = j / period 3 m at eq
          exact (Nat.mod_add_div i (period 3 m)).symm.trans
            (by rw [rem,eq,Nat.mod_add_div])
  have count : (∑ m ∈ A, 16 / period 3 m) = 14 := by unfold A; decide +kernel
  omega

#print axioms noTwo48
end Deletion

