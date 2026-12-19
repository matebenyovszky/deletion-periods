import BinaryChildren
namespace Deletion.BinarySizes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {m E b s : ℕ} {x : ℤ}

lemma Display.longHit (d : Display D 2 E a c b) (hit : Hits c (2*(2*E)) x) :
    Hits a (2*E) x := by
  have dv : ((2*E:ℕ):ℤ) ∣ ((2*(2*E):ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
  apply (Int.ModEq.of_dvd dv (Int.ModEq.trans hit d.long)).trans
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- A private witness of an old row can only migrate to the short row
or, for the distinguished row itself, to the long row. -/
lemma Display.transfer (d : Display D 2 E a c b) (sub : T ⊆ output D 2 E)
    (cov : Covers T c) (priv : Private D a m x) :
    m ∈ T ∨ (4 ∈ T ∧ x%4 = c 4%4) ∨ (2*(2*E) ∈ T ∧ m = 2*E) := by
  obtain ⟨n,hn,hit⟩ := cov x
  rcases mem_union.mp (sub hn) with old|nw
  · have eq := priv.2 _ (mem_erase.mp old).2 ((d.old old).mp hit)
    exact Or.inl (eq ▸ hn)
  · simp only [mem_insert,mem_singleton] at nw
    rcases nw with rfl|rfl
    · exact Or.inr (Or.inl ⟨hn,hit⟩)
    · exact Or.inr (Or.inr ⟨hn,(priv.2 _ d.member (d.longHit hit)).symm⟩)

theorem Display.forced (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (sub : T ⊆ output D 2 E) (cov : Covers T c) :
    2*(2*E) ∈ T ∧ (4 ∈ T ∨ 12 ∈ T) ∧
    ∀ m ∈ D.erase (2*E), m ≠ 3 → m ≠ 6 → m ≠ 12 → m ∈ T := by
  have co := d.subset p
  have cd : core ⊆ D := Subset.trans co (erase_subset _ _)
  have miss : 2*E ∉ core := fun j => notMem_erase _ _ (co j)
  have extra (n : ℕ) (hn : n ∈ D) (ne : n ∉ core) :
      n ∈ T ∨ (2*(2*E) ∈ T ∧ n = 2*E) := by
    obtain ⟨z,hz⟩ := witness d.irr d.original hn
    have left := (common cd d.irr d.original ne hz).2.1
    rcases d.transfer sub cov hz with old|⟨_,bad⟩|long
    · exact Or.inl old
    · exact (left (bad.trans eq)).elim
    · exact Or.inr long
  have n12 := co (show 12 ∈ core by decide)
  refine ⟨?_,?_,?_⟩
  · exact ((extra _ d.member miss).resolve_left (fun h => d.removed (sub h))).1
  · obtain ⟨z,hz⟩ := witness d.irr d.original (mem_erase.mp n12).2
    rcases d.transfer sub cov hz with old|⟨short,_⟩|⟨_,bad⟩
    · exact Or.inr old
    · exact Or.inl short
    · exact ((mem_erase.mp n12).1 bad).elim
  · intro n hn h3 h6 h12
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    by_cases two : n = 2
    · subst n
      obtain ⟨z,hz⟩ := witness d.irr d.original mem
      have even : z%2 = a 2%2 := hz.1
      rcases d.transfer sub cov hz with old|⟨_,bad⟩|⟨_,bad⟩
      · exact old
      · have := (d.parity p).2
        omega
      · exact (ne bad).elim
    · have off : n ∉ core := by simp [core,two,h3,h6,h12]
      exact (extra n mem off).resolve_right (fun h => ne h.2)

lemma Display.charge (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s)
    (eq : c 4%4 = a 12%4) (sub : T ⊆ output D 2 E) (cov : Covers T c)
    (R : Finset ℕ) (three : 3 ∈ T ∨ 3 ∈ R) (six : 6 ∈ T ∨ 6 ∈ R) :
    D.card ≤ T.card + R.card := by
  obtain ⟨ht,choice,force⟩ := d.forced p eq sub cov
  obtain ⟨u,hu,vals⟩ : ∃ u ∈ T, u = 4 ∨ u = 12 := by
    rcases choice with h|h
    · exact ⟨4,h,Or.inl rfl⟩
    · exact ⟨12,h,Or.inr rfl⟩
  have ne : u ≠ 2*(2*E) := by
    rcases vals with rfl|rfl
    · have := d.large
      omega
    · exact fun z => d.longFresh (z ▸ d.subset p (show 12 ∈ core by decide))
  let V := (T.erase (2*(2*E))).erase u
  have inc : D ⊆ insert (2*E) (insert 12 (V ∪ R)) := by
    intro m hm
    by_cases e : m = 2*E
    · exact mem_insert.mpr (Or.inl e)
    by_cases t : m = 12
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl t)))
    refine mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union.mpr ?_))))
    by_cases extra : m ∈ R
    · exact Or.inr extra
    have old := mem_erase.mpr ⟨e,hm⟩
    have keep : m ∈ T := by
      by_cases h3 : m = 3
      · subst m
        exact three.resolve_right extra
      by_cases h6 : m = 6
      · subst m
        exact six.resolve_right extra
      exact force m old h3 h6 t
    have nu : m ≠ u := by
      rcases vals with rfl|rfl
      · exact fun z => d.shortFresh (show 4 ∈ D.erase (2*E) from z ▸ old)
      · exact t
    have nl : m ≠ 2*(2*E) := fun z => d.longFresh (z ▸ old)
    exact Or.inl (mem_erase.mpr ⟨nu,mem_erase.mpr ⟨nl,keep⟩⟩)
  have size := card_le_card inc
  have first := card_insert_le (2*E) (insert 12 (V ∪ R))
  have second := card_insert_le 12 (V ∪ R)
  have both := card_union_le V R
  have ht' := mem_erase.mpr ⟨ne,hu⟩
  have pos := card_pos.mpr (show (T.erase (2*(2*E))).Nonempty from ⟨u,ht'⟩)
  have sz : V.card = T.card-1-1 := by unfold V; rw [card_erase_of_mem ht',card_erase_of_mem ht]
  rw [card_erase_of_mem ht] at pos
  omega

theorem Display.interval (d : Display D 2 E a c b) (p : Sizes (output D 2 E) c 5 s) :
    s = 5 ∨ (D.card - 2 ≤ s ∧ s ≤ D.card) := by
  by_cases eq : c 4%4 = a 12%4
  · obtain ⟨T,ts,sz,cv⟩ := p.fixed
    have cost := d.charge p eq ts cv {3,6} (by simp) (by simp)
    rw [show ({3,6}:Finset ℕ).card = 2 by decide] at cost
    exact Or.inr ⟨by omega,d.closedChild p eq⟩
  · exact Or.inl (d.openChild p eq)

#print axioms Display.longHit
#print axioms Display.transfer
#print axioms Display.forced
#print axioms Display.charge
#print axioms Display.interval
end Deletion.BinarySizes
