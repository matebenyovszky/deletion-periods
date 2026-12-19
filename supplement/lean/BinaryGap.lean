import BinaryTernary
import BinaryForced
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m E b s : ℕ} {x : ℤ}

def freeRows (V : Finset ℕ) := V.filter (fun m => ¬ 3 ∣ m)

/-- If one of the two ternary rows is omitted, the surviving rows
prime to three already cover, without changing any residues. -/
theorem Display.omit (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (sub : T ⊆ output D 2 E) (cov : Covers T c)
    (kind : m = 3 ∨ m = 6) (missing : m ∉ T) :
    Covers (freeRows (output D 2 E)) c := by
  have co := d.subset p
  have cd : core ⊆ D := Subset.trans co (erase_subset _ _)
  have old2 := co (show 2 ∈ core by decide)
  have oldM : m ∈ core := by rcases kind with rfl|rfl <;> decide
  obtain ⟨w,priv⟩ := witness d.irr d.original (cd oldM)
  obtain ⟨w2,w3⟩ := away d.irr d.original cd kind priv
  intro x
  by_cases two : x%2 = a 2%2
  · exact ⟨2,mem_filter.mpr ⟨mem_union.mpr (Or.inl old2),by decide⟩,(d.old old2).mpr two⟩
  by_cases four : x%4 = c 4%4
  · exact ⟨4,mem_filter.mpr ⟨mem_union.mpr (Or.inr (mem_insert_self _ _)),by decide⟩,four⟩
  obtain ⟨y,y3,y4,keep⟩ := moveThird T x w
  have same : w ≡ y [ZMOD 6] := eqSix (by omega) y3.symm
  obtain ⟨n,nt,hit⟩ := cov y
  have hn := sub nt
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
        exact missing (priv.2 _ (mem_erase.mp old).2 z ▸ nt)
      · exact w3 (y3.symm.trans (extraLabel d.irr d.original cd (mem_erase.mp old).2 inside dv ha))
    · simp only [mem_insert,mem_singleton] at nw
      rcases nw with rfl|rfl
      · exact (by decide : ¬ 3 ∣ 2*2) dv
      · have off : 2*E ∉ core := fun j => notMem_erase _ _ (co j)
        have dl := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left dv
        exact w3 (y3.symm.trans (extraLabel d.irr d.original cd d.member off dl (d.longHit hit)))
  · exact ⟨n,mem_filter.mpr ⟨hn,dv⟩,(keep n nt dv).trans hit⟩

lemma Display.freeBound (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (cover : Covers (freeRows (output D 2 E)) c) : s ≤ D.card - 2 := by
  let V := output D 2 E
  let L : Finset ℕ := {3,6,12}
  have sub : L ⊆ V := fun m hm => mem_union.mpr (Or.inl (d.subset p
    (show m ∈ core from (show L ⊆ core by decide +kernel) hm)))
  have inc : freeRows V ⊆ V \ L := by
    intro m hm
    obtain ⟨hin,miss⟩ := mem_filter.mp hm
    exact mem_sdiff.mpr ⟨hin,fun h => miss ((show ∀ n ∈ L, 3 ∣ n by decide +kernel) _ h)⟩
  have le := (p.displayed _ (filter_subset _ _) cover).trans (card_le_card inc)
  rw [card_sdiff_of_subset sub,show L.card = 3 by decide +kernel,
    show V.card = D.card + 1 from d.card] at le
  omega

theorem Display.gap (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) : s = D.card - 2 ∨ s = D.card := by
  obtain ⟨T,ts,sz,cv⟩ := p.fixed
  have small (m : ℕ) (kind : m = 3 ∨ m = 6) (miss : m ∉ T) : s = D.card - 2 := by
    have le := d.freeBound p (d.omit p eq ts cv kind miss)
    have cost := d.charge p eq ts cv {3,6} (by simp) (by simp)
    rw [show ({3,6}:Finset ℕ).card = 2 by decide] at cost
    omega
  by_cases th : 3 ∈ T
  · by_cases si : 6 ∈ T
    · have cost := d.charge p eq ts cv ∅ (Or.inl th) (Or.inl si)
      rw [card_empty] at cost
      have hi := d.closedChild p eq
      exact Or.inr (by omega)
    · exact Or.inl (small 6 (Or.inr rfl) si)
  · exact Or.inl (small 3 (Or.inl rfl) th)

/-- Universal restriction for the even distinguished row in 18(4). -/
theorem Display.threeValues {A : ℕ} (d : Display D A E a c b)
    (p : Sizes (output D A E) c 5 s) (ev : 2 ∣ A*E) :
    s = 5 ∨ s = D.card-2 ∨ s = D.card := by
  obtain ⟨rfl,_⟩ := d.slice p ev
  by_cases eq : c 4%4 = a 12%4
  · exact Or.inr (d.gap p eq)
  · exact Or.inl (d.openChild p eq)

#print axioms Display.omit
#print axioms Display.freeBound
#print axioms Display.gap
#print axioms Display.threeValues
end Deletion.BinarySizes
