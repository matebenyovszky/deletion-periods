import PinShapes
namespace Deletion.Digit
set_option autoImplicit false
open Finset GridCover Block

def chip (r s : ℤ) (w : ℕ) := if r = s then w else 0
def row (e w : ℕ) (b : ℤ) (a : ℕ → ℤ) (m : ℕ) :=
  chip (b % (↑(m.gcd e):ℤ)) (a m % (↑(m.gcd e):ℤ)) (w / period e m)

theorem column {D A : Finset ℕ} {a : ℕ → ℤ} {e w : ℕ}
    (cov : Covers D a) (sub : D ⊆ A) (ep : 0 < e) (wp : 0 < w)
    (all : ∀ m ∈ A, m ∣ e*w) (b : ℤ) : w ≤ ∑ m ∈ A, row e w b a m := by
  classical
  let S (m : ℕ) := (range w).filter fun i => Hits a m (shift e b i)
  have incl : range w ⊆ A.biUnion S := by
    intro i hi
    obtain ⟨m,hm,hit⟩ := cov (shift e b i)
    exact mem_biUnion.mpr ⟨m,sub hm,mem_filter.mpr ⟨hi,hit⟩⟩
  calc
    w = (range w).card := (card_range _).symm
    _ ≤ (A.biUnion S).card := card_le_card incl
    _ ≤ ∑ m ∈ A, (S m).card := card_biUnion_le
    _ ≤ ∑ m ∈ A, row e w b a m := by
      apply sum_le_sum
      intro m hm
      unfold row chip
      split
      next _ =>
        have pd := period_dvd ep (all m hm)
        have pp := Nat.pos_of_dvd_of_pos pd wp
        apply le_trans _ (card_range (w / period e m)).le
        apply card_le_card_of_injOn (fun i => i / period e m)
        · intro i hi
          apply mem_range.mpr
          rw [Nat.div_lt_iff_lt_mul pp,Nat.div_mul_cancel pd]
          exact mem_range.mp (mem_filter.mp hi).1
        · intro i hi j hj eq
          have rem : i % period e m = j % period e m :=
            fibre_hits ep (mem_filter.mp hi).2 (mem_filter.mp hj).2
          change i / period e m = j / period e m at eq
          exact (Nat.mod_add_div i (period e m)).symm.trans
            (by rw [rem,eq,Nat.mod_add_div])
      next no =>
        have empty : S m = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          have hit := (mem_filter.mp hi).2
          have dv := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m e)
          exact no ((stays (Nat.gcd_dvd_right m e) b i).symm.trans (Int.ModEq.of_dvd dv hit))
        simp [empty]

/-- At most one parent mod 4 can see two of the three rows at level 8.
All other parents have a lift avoiding all three. -/
theorem liftColumn (a : ℕ → ℤ) : ∃ t : ℤ, 0 ≤ t ∧ t < 4 ∧ ∀ u : ℤ, ∃ b : ℤ,
    b % 4 = u % 4 ∧ row 8 9 b a 8 + row 8 9 b a 24 + row 8 9 b a 72 ≤ chip (u%4) t 4 := by
  let t := if a 8 % 4 = a 24 % 4 then a 8 % 4 else a 72 % 4
  refine ⟨t,by unfold t;split <;> omega,by unfold t;split <;> omega,?_⟩
  intro u
  change ∃ b : ℤ, b%4 = u%4 ∧ chip (b%8) (a 8%8) 9 + chip (b%8) (a 24%8) 3 +
    chip (b%8) (a 72%8) 1 ≤ chip (u%4) t 4
  by_cases h : u%4 = t
  · have hh : chip (u % 4) t 4 = 4 := if_pos h
    rw [hh]
    by_cases q : u%8 = a 8%8
    · refine ⟨u+4,by omega,?_⟩
      unfold chip
      split_ifs <;> omega
    · refine ⟨u,rfl,?_⟩
      unfold chip
      split_ifs <;> omega
  · have one : ¬ (u%4 = a 8%4 ∧ u%4 = a 24%4) ∧ ¬ (u%4 = a 8%4 ∧ u%4 = a 72%4) ∧
        ¬ (u%4 = a 24%4 ∧ u%4 = a 72%4) := by
      unfold t at h
      split at h <;> omega
    have choose : ∃ b : ℤ, b%4 = u%4 ∧ b%8 ≠ a 8%8 ∧ b%8 ≠ a 24%8 ∧ b%8 ≠ a 72%8 := by
      by_cases good : u%8 ≠ a 8%8 ∧ u%8 ≠ a 24%8 ∧ u%8 ≠ a 72%8
      · exact ⟨u,rfl,good⟩
      exact ⟨u+4,by omega,by omega,by omega,by omega⟩
    obtain ⟨b,hb,x,y,z⟩ := choose
    exact ⟨b,hb,by simp [chip,x,y,z]⟩

#print axioms column
#print axioms liftColumn
end Deletion.Digit
