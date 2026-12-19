import EightScreen
namespace Deletion.BinarySizes
open Finset Digit GridCover
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {D : Finset ℕ} {a c : ℕ → ℤ} {A E b r s : ℕ}

/-- A column avoiding row 2 and all three rows with binary part 8.
Averaging over the four available columns would lose this obstruction. -/
def lowColumn (m : ℕ) :=
  if m = 2 ∨ m = 8 ∨ m = 24 ∨ m = 72 then 0 else 9 / period 8 m

theorem lowColumnBound (cov : Covers D a) (dv : ∀ m ∈ D, m ∣ 72) :
    9 ≤ ∑ m ∈ D, lowColumn m := by
  obtain ⟨t,t0,t4,lift⟩ := liftColumn a
  obtain ⟨u,u2,u4⟩ : ∃ u : ℤ, u%2 ≠ a 2%2 ∧ u%4 ≠ t := by
    by_cases h : (a 2+1)%4 = t
    · exact ⟨a 2+3,by omega,by omega⟩
    · exact ⟨a 2+1,by omega,h⟩
  obtain ⟨v,v4,vl⟩ := lift u
  rw [chip,if_neg u4] at vl
  apply (column (e:=8) (w:=9) cov (Subset.refl _) (by decide) (by decide) dv v).trans
  apply sum_le_sum
  intro m _
  unfold lowColumn
  split
  next h =>
    rcases h with rfl|rfl|rfl|rfl
    · change chip (v%2) (a 2%2) 9 ≤ 0
      unfold chip
      split <;> omega
    all_goals omega
  next _ =>
    unfold Digit.row chip
    split
    · exact le_rfl
    · exact Nat.zero_le _

theorem Display.room72 (d : Display D A E a c b) (ss : D ⊆ divisors 72) :
    D ⊆ room 72 (A*E) A := by
  intro m hm
  refine mem_sdiff.mpr ⟨ss hm,?_⟩
  have ep := d.irr.1 _ d.member
  have ne : 2*A ≠ A*E := by
    intro eq
    have e := Nat.mul_left_cancel d.pos ((Nat.mul_comm A 2).trans eq)
    exact (by decide : ¬ Nat.Coprime 2 2) (e.symm ▸ d.odd)
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact d.shortFresh (mem_erase.mpr ⟨ne,hm⟩)
  · exact d.longFresh (mem_erase.mpr ⟨by omega,hm⟩)

theorem noTwelve (d : Display D 4 3 a c b) (lc : D.lcm id = 72)
    (ss : D ⊆ divisors 72) : False := by
  have h := capacityMin (e:=36) (w:=2) d.irr.minimal (by decide) (by decide) lc
  have lo := h.trans (sum_le_sum_of_subset_of_nonneg (d.room72 ss) (fun _ _ _ => Nat.zero_le _))
  exact (by decide +kernel : ¬ 2 ≤ ∑ m ∈ room 72 (4*3) 4, cap 36 2 m) lo

theorem eighteen (d : Display D 2 9 a c b) (lc : D.lcm id = 72)
    (ss : D ⊆ divisors 72) (sz : D.card = 8)
    (p : Sizes (output D 2 9) c r s) : r = 5 ∧ (s = 5 ∨ s = 8) := by
  have check : ∀ U ∈ powersetCard 8 (room 72 (2*9) 2), 2 ∈ U → 18 ∈ U → 27 ≤ ∑ m ∈ U, fee m →
      4 ≤ ∑ m ∈ U, cap 18 4 m → Five.D ⊆ output U 2 9 := by decide +kernel
  have f := feeLower d.original (fun m hm => (mem_filter.mp (ss hm)).2.2)
  have low := capacityMin (e:=18) (w:=4) d.irr.minimal (by decide) (by decide) lc
  have eq := (p.five d.good).mpr (check _ (mem_powersetCard.mpr ⟨d.room72 ss,sz⟩) (needTwo72 ss d.irr.minimal) d.member f low)
  subst r
  have h := d.restriction p (by decide)
  exact ⟨rfl,by omega⟩

def sixSet (t : ℕ) := (room 72 6 2).erase t

theorem sixCases (d : Display D 2 3 a c b) (ss : D ⊆ divisors 72)
    (two : 2 ∈ D) (sz : D.card = 8) :
    D = sixSet 8 ∨ D = sixSet 24 ∨ D = sixSet 72 := by
  have check : ∀ U ∈ powersetCard 8 (room 72 6 2), 2 ∈ U → 9 ≤ ∑ m ∈ U, lowColumn m →
      U = sixSet 8 ∨ U = sixSet 24 ∨ U = sixSet 72 := by decide +kernel
  have low := lowColumnBound d.original (fun m hm => (mem_filter.mp (ss hm)).2.2)
  exact check D (mem_powersetCard.mpr ⟨d.room72 ss,sz⟩) two low

#print axioms lowColumnBound
#print axioms noTwelve
#print axioms eighteen
#print axioms sixCases
end Deletion.BinarySizes


