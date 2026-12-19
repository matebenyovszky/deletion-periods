import GridCover

namespace Deletion.Digit
set_option autoImplicit false
open Finset GridCover Block

/-- Capacity on a fibre missed by all rows with modulus dividing e. -/
def cap (e w m : ℕ) := if m ∣ e then 0 else w / GridCover.period e m

/-- A relative period divides the length of any complete fibre. -/
theorem period_dvd {m e w : ℕ} (ep : 0 < e) (dv : m ∣ e*w) : period e m ∣ w := by
  have h : Hits (fun _ => 0) m (shift e 0 w) := by
    unfold Hits shift
    rw [zero_add]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, sub_zero]
    exact Int.natCast_dvd_natCast.mpr dv
  have h0 : Hits (fun _ => 0) m (shift e 0 0) := by simp [Hits,shift,Int.ModEq]
  exact Nat.modEq_zero_iff_dvd.mp (fibre_hits ep h h0)

/-- At a private point of a row not dividing e, no divisor of e hits any point
of the fibre. Other rows hit at most once per block of their relative period. -/
theorem capacityMin {D : Finset ℕ} {e w : ℕ} (mi : MIN D) (ep : 0 < e)
    (wp : 1 < w) (lc : D.lcm id = e*w) : w ≤ ∑ m ∈ D, cap e w m := by
  classical
  obtain ⟨a,cov,priv⟩ := mi
  have ex : ∃ d ∈ D, ¬ d ∣ e := by
    by_contra! h
    have dv : D.lcm id ∣ e := Finset.lcm_dvd h
    rw [lc] at dv
    have le := Nat.le_of_dvd ep dv
    have lt := Nat.mul_lt_mul_of_pos_left wp ep
    rw [Nat.mul_one] at lt
    exact (Nat.not_lt_of_le le) lt
  obtain ⟨d,hd,nd⟩ := ex
  obtain ⟨b,_,only⟩ := priv d hd
  let S (m : ℕ) := (range w).filter fun i => Hits a m (shift e b i)
  have sub : range w ⊆ D.biUnion S := by
    intro i hi
    obtain ⟨m,hm,hit⟩ := cov (shift e b i)
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨hi,hit⟩⟩
  calc
    w = (range w).card := (card_range _).symm
    _ ≤ (D.biUnion S).card := card_le_card sub
    _ ≤ ∑ m ∈ D, (S m).card := card_biUnion_le
    _ ≤ ∑ m ∈ D, cap e w m := by
      apply sum_le_sum
      intro m hm
      unfold cap
      split
      next dv =>
        have empty : S m = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          have hit := (mem_filter.mp hi).2
          have eq := only m hm ((stays dv b i).symm.trans hit)
          exact nd (eq ▸ dv)
        simp [empty]
      next _ =>
        have dvd : m ∣ D.lcm id := dvd_lcm hm
        rw [lc] at dvd
        have pd := period_dvd ep dvd
        have pp := Nat.pos_of_dvd_of_pos pd (by omega)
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

theorem capacity {D : Finset ℕ} {e w : ℕ} (irr : IRR D) (ep : 0 < e)
    (wp : 1 < w) (lc : D.lcm id = e*w) : w ≤ ∑ m ∈ D, cap e w m :=
  capacityMin irr.minimal ep wp lc

#print axioms capacityMin
#print axioms capacity
end Deletion.Digit
