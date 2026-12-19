import FreshSplit

namespace Deletion.GridCover
open Finset
set_option autoImplicit false

/-- Extending the distinguished modulus by R only changes the last
    split modulus. New input rows may be any divisors of e*R. -/
theorem Legal.step {D D' : Finset ℕ} {e u R w : ℕ} {m : ℕ → ℕ}
    (h : Legal D e u m) (hu : 2 ≤ u) (hp : R.Prime) (cr : R.Coprime u)
    (old : ∀ n ∈ D, n ∣ e * w) (cw : R.Coprime w)
    (types : ∀ n ∈ D', n ∈ D ∨ n ∣ e * R) :
    ∃ m', Legal D' (e*R) u m' ∧ ∀ b, b < u-1 → m' b = m b := by
  obtain ⟨A,E,ap,ep,ae,co,supp,H,first,_,hh⟩ := h.labels
  have up : 0 < u := by omega
  have er : 0 < e := by rw [ae];exact Nat.mul_pos ap ep
  have newco := co.mul_left cr
  let G (b : ℕ) := if b = u-1 then E*R else H b
  let m' (b : ℕ) := A * G b * u
  have same (b : ℕ) (hb : b < u) (ne : b ≠ u-1) : m' b = m b := by
    unfold m' G
    rw [if_neg ne,← (hh b hb).2]
  have low (b : ℕ) (hb : b < u) : H b < E*R := by
    have lt := Nat.mul_lt_mul_of_pos_left hp.one_lt ep
    rw [Nat.mul_one] at lt
    exact (Nat.le_of_dvd ep (hh b hb).1).trans_lt lt
  have div (b : ℕ) (hb : b < u) : G b ∣ E*R := by
    unfold G
    split
    · exact dvd_refl _
    · exact dvd_mul_of_dvd_left (hh b hb).1 R
  have dg : e*R = A*(E*R) := by rw [ae,Nat.mul_assoc]
  refine ⟨m',⟨⟨A,E*R,ap,Nat.mul_pos ep hp.pos,dg,newco,supp,G,?_,?_,
    fun b hb => ⟨div b hb,rfl⟩⟩,?_,?_,?_⟩,?_⟩
  · rw [show G 0 = H 0 from if_neg (by omega),first]
  · exact if_pos rfl
  · intro i hi j hj eq
    have iu := mem_range.mp hi
    have ju := mem_range.mp hj
    have ge : G i = G j := Nat.mul_left_cancel ap (Nat.mul_right_cancel up eq)
    by_cases ie : i = u-1
    · by_cases je : j = u-1
      · exact ie.trans je.symm
      · rw [show G i = E*R from if_pos ie,show G j = H j from if_neg je] at ge
        exact ((low j ju).ne ge.symm).elim
    by_cases je : j = u-1
    · rw [show G i = H i from if_neg ie,show G j = E*R from if_pos je] at ge
      exact ((low i iu).ne ge).elim
    exact h.inj hi hj ((same i iu ie).symm.trans (eq.trans (same j ju je)))
  · intro b hb mem
    rcases types _ mem with prev|dv
    · by_cases be : b = u-1
      · have d := old _ prev
        have big : m' b = e*R*u := by
          unfold m' G
          rw [if_pos be,← dg]
        rw [big] at d
        have rw' := Nat.dvd_of_mul_dvd_mul_left er (dvd_trans (dvd_mul_right (e*R) u) d)
        exact (hp.coprime_iff_not_dvd.mp cw) rw'
      · rw [same b hb be] at prev
        exact h.fresh b hb prev
    · rw [dg] at dv
      exact newNotOld ap newco hu dv
  · intro b hb
    have pos := Nat.pos_of_dvd_of_pos (div b hb) (Nat.mul_pos ep hp.pos)
    obtain ⟨c,ec⟩ := div b hb
    exact ⟨A*G b,c,Nat.mul_pos ap pos,by rw [dg,ec,Nat.mul_assoc],rfl,
      Nat.Coprime.of_dvd_left (show c ∣ E*R by rw [ec]; exact dvd_mul_left _ _) newco⟩
  · intro b hb
    exact same b (by omega) (by omega)

#print axioms Legal.step
end Deletion.GridCover
