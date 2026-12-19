import ExtremalScheme
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {n a i j : ℕ} {S : Finset ℕ} {x : ℤ} {r : ℕ → ℤ}

lemma Scheme.path (sch : Scheme S n a r) (sub : S ⊆ range a)
    (z : ZeroAt a x)
    (m : ℕ) (hm : m ∈ family n a S) (hit : Hits r m x) :
    (tag n x = n-1 ∧ m = n*2^a) ∨
    (∃ i ∈ S, rank S i < n-1 ∧ tag n x = rank S i ∧ m = n*2^i) := by
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have act := (sch.mix i hi x).mp hit
    rcases mem_insert.mp hi with eqtop|hs
    · subst i
      rw [Active,if_pos rfl] at act
      exact Or.inl ⟨act.1,rfl⟩
    have lt := mem_range.mp (sub hs)
    rw [Active,if_neg lt.ne] at act
    split at act
    · exact Or.inr ⟨i,hs,by assumption,act.1,rfl⟩
    · exact (act.2.2 (z.down lt.le)).elim
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have le := mem_range.mp (mem_filter.mp hi).1
    exact (((sch.pure i (mem_filter.mp hi).2.1 x).mp hit).2 (z.down (by omega))).elim

lemma Scheme.branch (sch : Scheme S n a r) (sub : S ⊆ range a)
    (side : Side j x) (t : tag n x = n-1)
    (m : ℕ) (hm : m ∈ family n a S) (hit : Hits r m x) (le : j ≤ a) :
    (m = 2^j ∧ (j ∉ S ∨ rank S j < n-1)) ∨
    (m = n*2^j ∧ j ∈ S ∧ n-1 ≤ rank S j) := by
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have act := (sch.mix i hi x).mp hit
    rcases mem_insert.mp hi with eqtop|hs
    · subst i
      rw [Active,if_pos rfl] at act
      exact (side.2 (act.2.down le)).elim
    have lt := mem_range.mp (sub hs)
    rw [Active,if_neg lt.ne] at act
    split at act
    · have := act.1
      omega
    · have eq := act.2.unique side
      subst i
      exact Or.inr ⟨rfl,hs,by omega⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have eq := ((sch.pure i (mem_filter.mp hi).2.1 x).mp hit).unique side
    subst i
    exact Or.inl ⟨rfl,(mem_filter.mp hi).2.2⟩

theorem minimalFamily (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : MIN (family n a S) := by
  obtain ⟨r,sch⟩ := scheme hn odd S a
  have cov := sch.cover hn sub many
  refine ⟨r,cov,?_⟩
  have wit (m : ℕ) (x : ℤ) (only : ∀ l ∈ family n a S, Hits r l x → l = m) :
      ∃ y, Hits r m y ∧ ∀ l ∈ family n a S, Hits r l y → l = m := by
    obtain ⟨l,hl,hit⟩ := cov x
    exact ⟨x,only l hl hit ▸ hit,only⟩
  have branch (j : ℕ) (pos : 0 < j) : ∃ x, Side j x ∧ tag n x = n-1 := by
    obtain ⟨x,t,hx⟩ := crt odd (n-1) j (2^(j-1))
    exact ⟨x,(sideIff pos).mpr hx,(tagIff hn (by omega)).mpr t⟩
  intro m hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rcases mem_insert.mp hi with eqtop|hs
    · subst i
      obtain ⟨x,t,z⟩ := crt odd (n-1) a 0
      have tagx := (tagIff hn (i:=n-1) (by omega)).mpr t
      have zero : ZeroAt a x := by simpa [ZeroAt] using z
      apply wit _ x
      intro l hl hit
      rcases sch.path sub zero l hl hit with top|⟨j,hj,lt,e,_⟩
      · exact top.2
      · omega
    by_cases low : rank S i < n-1
    · obtain ⟨x,t,z⟩ := crt odd (rank S i) a 0
      have tagx := (tagIff hn (i:=rank S i) (by omega)).mpr t
      have zero : ZeroAt a x := by simpa [ZeroAt] using z
      apply wit _ x
      intro l hl hit
      rcases sch.path sub zero l hl hit with ⟨e,_⟩|⟨j,hj,lt,e,eq⟩
      · omega
      · rwa [rankInj hj hs (e.symm.trans tagx)] at eq
    · have pos : 0 < i := by
        by_contra! h
        rw [show i=0 by omega] at low
        simp [rank] at low
        omega
      obtain ⟨x,side,t⟩ := branch i pos
      apply wit _ x
      intro l hl hit
      rcases sch.branch sub side t l hl hit (mem_range.mp (sub hs)).le with ⟨_,h|h⟩|⟨e,_⟩
      · exact (h hs).elim
      · exact (low h).elim
      · exact e
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨le,pos,ok⟩ := mem_filter.mp hi
    have lt := mem_range.mp le
    obtain ⟨x,side,t⟩ := branch i pos
    apply wit _ x
    intro l hl hit
    rcases sch.branch sub side t l hl hit (by omega) with ⟨e,_⟩|⟨_,h,late⟩
    · exact e
    · exact ((ok.resolve_left (not_not.mpr h)).not_ge late).elim

theorem primeFamily (hp : n.Prime) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) : (family n a S).card = a+n ∧ IRR (family n a S) :=
  primeCandidate hp odd sub (minimalFamily hp.one_lt odd sub many)

#print axioms minimalFamily
#print axioms primeFamily
end Deletion.Extremal
