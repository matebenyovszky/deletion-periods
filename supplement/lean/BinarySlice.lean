import BinaryDisplay

namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {D T : Finset ℕ} {a c : ℕ → ℤ} {r s A E b : ℕ}

theorem uniqueFive (g : Good T) (sz : T.card = 5) (cov : Covers T a) : T = Five.D := by
  obtain ⟨V,sub,mi⟩ := extractMinimal cov
  have gv : Good V := fun m hm => g m (sub hm)
  have low := atLeastFive gv mi.1
  have same := eq_of_subset_of_card_le sub (show T.card ≤ V.card by omega)
  subst V
  obtain ⟨per,divs,weight⟩ := Digit.seven g ⟨a,mi⟩ (by omega)
  have only : ∀ n ∈ Digit.fourPeriods, Digit.F n ≤ 4 → n = 12 := by decide +kernel
  rw [only _ per (by omega),show Digit.divisors 12 = Five.D by decide +kernel] at divs
  exact eq_of_subset_of_card_le divs (by rw [sz]; decide +kernel)

theorem Sizes.five (h : Sizes D c r s) (g : Good D) : r = 5 ↔ Five.D ⊆ D := by
  constructor
  · intro eq
    obtain ⟨T,sub,sz,a,cov⟩ := h.free
    rwa [uniqueFive (show Good T from fun m hm => g _ (sub hm)) (sz.trans eq) cov] at sub
  · intro sub
    have le := h.lower _ sub _ Five.cover
    rw [show Five.D.card = 5 by decide +kernel] at le
    obtain ⟨T,ts,sz,a,cov⟩ := h.free
    have lo := atLeastFive (show Good T from fun m hm => g _ (ts hm)) cov
    omega

lemma Display.removed (d : Display D A E a c b) : A*E ∉ output D A E := by
  have ne : E ≠ 2 := by
    intro eq
    have hh := d.odd
    rw [eq] at hh
    exact (by decide : ¬ Nat.Coprime 2 2) hh
  have bound : 2*A < A*E := Nat.mul_lt_mul_of_pos_right (show 2 < E from by
    have := d.large
    omega) d.pos |>.trans_eq (Nat.mul_comm E A)
  have ep := d.irr.1 _ d.member
  simp only [output,mem_union,mem_erase,mem_insert,mem_singleton]
  omega

/-- The arithmetic reduction at the start of Theorem 18(4). -/
theorem Display.slice (d : Display D A E a c b) (p : Sizes (output D A E) c 5 s)
    (ev : 2 ∣ A*E) : A = 2 ∧ ({2,3,6,12} : Finset ℕ) ⊆ D.erase (A*E) := by
  have inc := (p.five d.good).mp rfl
  have no : A*E ∉ Five.D := fun hh => d.removed (inc hh)
  have ep := d.irr.1 _ d.member
  have notLong : 2*(A*E) ∉ Five.D := by
    simp only [Five.D,mem_insert,mem_singleton] at no ⊢
    omega
  have need : 2*A ∈ Five.D := by
    by_contra miss
    have sub : Five.D ⊆ D.erase (A*E) := by
      intro m hm
      rcases mem_union.mp (inc hm) with old|nw
      · exact old
      · simp only [mem_insert,mem_singleton] at nw
        rcases nw with rfl|rfl
        · exact (miss hm).elim
        · exact (notLong hm).elim
    exact d.irr.2.2 ⟨_,erase_ssubset d.member,Five.res,by
      intro x
      obtain ⟨m,hm,hit⟩ := Five.cover x
      exact ⟨m,sub hm,hit⟩⟩
  have evenA : 2 ∣ A := d.odd.dvd_of_dvd_mul_right ev
  have cop : Nat.Coprime 3 A := by
    obtain ⟨j,eq⟩ := d.power
    rw [eq]
    exact (by decide : Nat.Coprime 3 2).pow_right j
  have six : A ≠ 6 := by
    intro eq
    rw [eq] at cop
    exact (by decide : ¬ Nat.Coprime 3 6) cop
  have eq : A = 2 := by
    simp only [Five.D,mem_insert,mem_singleton] at need
    omega
  refine ⟨eq,?_⟩
  intro m hm
  have hh : m ∈ Five.D ∧ m ≠ 4 := by
    simp only [Five.D,mem_insert,mem_singleton] at hm ⊢
    omega
  rcases mem_union.mp (inc hh.1) with old|nw
  · exact old
  · simp only [mem_insert,mem_singleton] at nw
    rcases nw with sh|ll
    · exact (hh.2 (by omega)).elim
    · exact (notLong (ll ▸ hh.1)).elim

#print axioms uniqueFive
#print axioms Sizes.five
#print axioms Display.removed
#print axioms Display.slice
end Deletion.BinarySizes
