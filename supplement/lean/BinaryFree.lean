import BinaryShape
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {E b s : ℕ}

/-- The converse to the extra-row obstruction. Changing only the
ternary coordinate reaches the unique open cell of the four old rows. -/
theorem Display.sufficient (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (clean : ∀ m ∈ D, m ∉ core → ¬ 3 ∣ m) :
    Covers (freeRows (output D 2 E)) c := by
  have co := d.subset p
  have cd : core ⊆ D := Subset.trans co (erase_subset _ _)
  have old2 := co (show 2 ∈ core by decide)
  obtain ⟨w,priv⟩ := witness d.irr d.original (cd (show 12 ∈ core by decide))
  have w12 : w%12 = a 12%12 := priv.1
  have w2 : w%2 ≠ a 2%2 := priv.avoid cd (n:=2) (by decide) (by decide)
  intro x
  by_cases two : x%2 = a 2%2
  · exact ⟨2,mem_filter.mpr ⟨mem_union.mpr (Or.inl old2),by decide⟩,(d.old old2).mpr two⟩
  by_cases four : x%4 = c 4%4
  · exact ⟨4,mem_filter.mpr ⟨mem_union.mpr (Or.inr (mem_insert_self _ _)),by decide⟩,four⟩
  obtain ⟨y,y3,y4,keep⟩ := moveThird (output D 2 E) x w
  have same : w ≡ y [ZMOD 6] := eqSix (by omega) y3.symm
  obtain ⟨n,hn,hit⟩ := d.cover y
  by_cases dv : 3 ∣ n
  · exfalso
    rcases mem_union.mp hn with old|nw
    · have ha := (d.old old).mp hit
      by_cases inside : n ∈ core
      · by_cases twelve : n = 12
        · subst n
          have h : y%12 = a 12%12 := ha
          omega
        have small : n ∣ 6 := by
          simp only [core,mem_insert,mem_singleton] at inside
          rcases inside with rfl|rfl|rfl|rfl <;> first | decide | contradiction
        have z : Hits a n w :=
          (Int.ModEq.of_dvd (show (n:ℤ) ∣ 6 from Int.natCast_dvd_natCast.mpr small) same).trans ha
        exact twelve (priv.2 _ (mem_erase.mp old).2 z)
      · exact clean _ (mem_erase.mp old).2 inside dv
    · simp only [mem_insert,mem_singleton] at nw
      rcases nw with rfl|rfl
      · exact (by decide : ¬ 3 ∣ 2*2) dv
      · have off : 2*E ∉ core := fun j => notMem_erase _ _ (co j)
        exact clean _ d.member off ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left dv)
  · exact ⟨n,mem_filter.mpr ⟨hn,dv⟩,(keep n hn dv).trans hit⟩

theorem Display.discount (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) :
    s = D.card-2 ↔ ∀ m ∈ D, m ∉ core → ¬ 3 ∣ m := by
  have size := card_pos.mpr (show D.Nonempty from ⟨_,d.member⟩)
  constructor
  · intro sz
    exact d.extraFree p eq (by omega)
  · intro clean
    have le := d.freeBound p (d.sufficient p eq clean)
    rcases d.gap p eq with lo|hi
    · exact lo
    · omega

#print axioms Display.sufficient
#print axioms Display.discount
end Deletion.BinarySizes
