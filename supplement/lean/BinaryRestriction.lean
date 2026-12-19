import BinaryGap
import BinaryLimit
namespace Deletion.BinarySizes
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m E b s : ℕ} {x : ℤ}

lemma Display.cheap (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (lt : s < D.card) : Covers (freeRows (output D 2 E)) c := by
  obtain ⟨T,ts,sz,cv⟩ := p.fixed
  by_cases th : 3 ∈ T
  · by_cases si : 6 ∈ T
    · have cost := d.charge p eq ts cv ∅ (Or.inl th) (Or.inl si)
      rw [card_empty] at cost
      omega
    · exact d.omit p eq ts cv (Or.inr rfl) si
  · exact d.omit p eq ts cv (Or.inl rfl) th

theorem Display.extraFree (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (lt : s < D.card) :
    ∀ m ∈ D, m ∉ core → ¬ 3 ∣ m := by
  intro m hm off dv
  obtain ⟨z,hz⟩ := witness d.irr d.original hm
  have sub : core ⊆ D := Subset.trans (d.subset p) (erase_subset _ _)
  have miss := (common sub d.irr d.original off hz).2.1
  rcases d.transfer (filter_subset _ _) (d.cheap p eq lt) hz with old|⟨_,bad⟩|⟨long,rfl⟩
  · exact (mem_filter.mp old).2 dv
  · exact miss (bad.trans eq)
  · exact (mem_filter.mp long).2 (dvd_mul_of_dvd_right dv _)

/-- The closed child cannot give a discount until the input has
at least twelve rows. No external classification is assumed. -/
theorem Display.twelve (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (lt : s < D.card) : 12 ≤ D.card := by
  by_contra small
  have off : 2*E ∉ core := fun j => notMem_erase _ _ (d.subset p j)
  have f := d.extraFree p eq lt
  have ne3 := f _ d.member off
  have ne4 : ¬ 4 ∣ 2*E := by
    have := (Nat.prime_two.coprime_iff_not_dvd).mp d.odd
    omega
  have gt := d.large
  have pos := Nat.pos_of_ne_zero (nonzero d.irr.1)
  have sub : D ⊆ divisors (D.lcm id) := by
    intro m hm
    have v : m ∣ D.lcm id := dvd_lcm hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos v)),d.irr.1 _ hm,v⟩
  have low := jenkinSimpson d.irr.1 d.irr.minimal
  have hi : D.lcm id ≤ 1024 := (periodBound (nonzero d.irr.1)).trans
    (Nat.pow_le_pow_right (by decide) (by omega : F (D.lcm id) ≤ 10))
  have dd : 12 ∣ D.lcm id := dvd_lcm (mem_erase.mp (d.subset p (show 12 ∈ core by decide))).2
  obtain ⟨i,fact⟩ := dd
  have test : ∀ e ∈ divisors (D.lcm id), 2 < e → 2 ∣ e → ¬ 4 ∣ e → ¬ 3 ∣ e →
      (eligible (D.lcm id) e).card ≤ F (D.lcm id) := by
    rw [fact]
    rw [fact] at low
    exact countLimit ⟨i,by omega⟩ (by change 0 < i; omega) (by change F (12*i) ≤ 10; omega)
  have bound := test _ (sub d.member) (by omega) (dvd_mul_right _ _) ne4 ne3
  have incl : D ⊆ eligible (D.lcm id) (2*E) := by
    intro m hm
    refine mem_filter.mpr ⟨sub hm,?_,?_,?_⟩
    · by_cases mem : m ∈ core
      · simp only [core,mem_insert,mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl <;> decide
      · exact Or.inl (f m hm mem)
    · rintro rfl
      exact d.shortFresh (mem_erase.mpr ⟨by omega,hm⟩)
    · rintro rfl
      exact d.longFresh (mem_erase.mpr ⟨by omega,hm⟩)
  have := (card_le_card incl).trans bound
  omega

theorem Display.restriction {A : ℕ} (d : Display D A E a c b)
    (p : Sizes (output D A E) c 5 s) (ev : 2 ∣ A*E) :
    s = 5 ∨ s = D.card ∨ (12 ≤ D.card ∧ s = D.card-2) := by
  obtain ⟨rfl,_⟩ := d.slice p ev
  by_cases eq : c 4%4 = a 12%4
  · have size := card_pos.mpr (show D.Nonempty from ⟨_,d.member⟩)
    rcases d.gap p eq with h|h
    · exact Or.inr (Or.inr ⟨d.twelve p eq (by omega),h⟩)
    · exact Or.inr (Or.inl h)
  · exact Or.inl (d.openChild p eq)

#print axioms Display.cheap
#print axioms Display.extraFree
#print axioms Display.twelve
#print axioms Display.restriction
end Deletion.BinarySizes
