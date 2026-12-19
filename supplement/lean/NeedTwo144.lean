import Low144
import High144
namespace Deletion.Digit.Tree
open Finset
set_option autoImplicit false
set_option maxHeartbeats 6000000

private def M : Finset ℕ := {8,24,72}
private def P : Finset ℕ := {16,48,144}

private theorem midForm (a : ℕ → ℤ) {x v : ℤ} (h : x%8 = v%8) :
    load M a x = chip (v%8) (a 8%8) 9 + chip (v%8) (a 24%8) 3 + chip (v%8) (a 72%8) 1 := by
  simp [load,M,sum_insert]
  change chip (x%8) (a 8%8) 9 + (chip (x%8) (a 24%8) 3 + chip (x%8) (a 72%8) 1) = _
  rw [h,add_assoc]

private theorem topForm (a : ℕ → ℤ) (x : ℤ) :
    load P a x = row 16 9 x a 16 + row 16 9 x a 48 + row 16 9 x a 144 := by
  simp [load,P,sum_insert,add_assoc]

theorem highBound (a : ℕ → ℤ) : ∃ t : ℤ, ∀ u : ℤ, ∃ x : ℤ, x%4 = u%4 ∧
    load H a x ≤ budget (u%4) (a 8%4) (a 24%4) (a 72%4) (t%4) := by
  obtain ⟨t,t0,t8,pick⟩ := top a
  refine ⟨t,fun u => ?_⟩
  obtain ⟨v,hv,m⟩ := chooseMiddle u (a 8) (a 24) (a 72) t
  obtain ⟨x,hx,high⟩ := pick v
  refine ⟨x,by omega,le_trans ?_ m⟩
  have eq : load H a x = load M a x + load P a x := by
    unfold load
    rw [show H = M ∪ P by decide +kernel,sum_union (by decide +kernel : Disjoint M P)]
  rw [eq,midForm a hx,topForm]
  unfold middle
  rw [Int.emod_eq_of_lt t0 t8]
  exact Nat.add_le_add_left high _

/-- At most three active high rows can spoil just one of the four
classes modulo 4, with a loss of at most four units there. -/
theorem sparseBound (a : ℕ → ℤ) {J : Finset ℕ} (jh : J ⊆ H) (size : J.card ≤ 3) :
    ∃ p : ℤ, ∀ u : ℤ, ∃ x : ℤ, x%4 = u%4 ∧ load J a x ≤ chip (u%4) (p%4) 4 := by
  have test : ∀ A ∈ H.powerset, A.card ≤ 3 →
      (∃ i ∈ P, A ⊆ insert i M) ∨ (∃ i ∈ M, A ⊆ insert i P) := by decide +kernel
  rcases test J (mem_powerset.mpr jh) size with ⟨i,hi,sub⟩|⟨i,hi,sub⟩
  · obtain ⟨p,hp,p4,pick⟩ := liftColumn a
    refine ⟨p,fun u => ?_⟩
    obtain ⟨v,hv,m⟩ := pick u
    have choice : ∃ x : ℤ, x%8 = v%8 ∧ x%16 ≠ a i%16 := by
      by_cases h : v%16 = a i%16
      · exact ⟨v+8,by omega,by omega⟩
      · exact ⟨v,rfl,h⟩
    obtain ⟨x,hx,no⟩ := choice
    refine ⟨x,by omega,le_trans (load_mono sub a x) ?_⟩
    have dv : ∀ j ∈ P, j.gcd 16 = 16 ∧ j ∉ M := by decide +kernel
    have zero : row 16 9 x a i = 0 := by
      unfold row
      rw [(dv i hi).1]
      exact if_neg no
    have eq : load (insert i M) a x = load M a x := by
      unfold load
      rw [sum_insert (dv i hi).2,zero,zero_add]
    rw [eq,midForm a hx,Int.emod_eq_of_lt hp p4]
    exact m
  · obtain ⟨p,hp,p8,pick⟩ := top a
    refine ⟨p,fun u => ?_⟩
    have choice : ∃ v : ℤ, v%4 = u%4 ∧ v%8 ≠ a i%8 := by
      by_cases h : u%8 = a i%8
      · exact ⟨u+4,by omega,by omega⟩
      · exact ⟨u,rfl,h⟩
    obtain ⟨v,hv,no⟩ := choice
    obtain ⟨x,hx,high⟩ := pick v
    refine ⟨x,by omega,le_trans (load_mono sub a x) ?_⟩
    have dv : ∀ j ∈ M, j.gcd 16 = 8 ∧ j ∉ P := by decide +kernel
    have zero : row 16 9 x a i = 0 := by
      unfold row
      rw [(dv i hi).1]
      exact if_neg (show x%8 ≠ a i%8 by omega)
    have eq : load (insert i P) a x = load P a x := by
      unfold load
      rw [sum_insert (dv i hi).2,zero,zero_add]
    rw [eq,topForm]
    apply high.trans
    unfold chip
    split_ifs <;> omega

theorem needTwo144 {D : Finset ℕ} {a : ℕ → ℤ} (sub : D ⊆ divisors 144)
    (size : D.card ≤ 10) (cov : Covers D a) : 2 ∈ D := by
  by_contra no
  have incl : D ⊆ L ∪ H := by
    rw [show L ∪ H = (divisors 144).erase 2 by decide +kernel]
    exact fun m hm => mem_erase.mpr ⟨fun h => no (h ▸ hm),sub hm⟩
  by_cases all : L ⊆ D
  · let J := D \ L
    have jh : J ⊆ H := by
      intro i hi
      obtain ⟨h,n⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (incl h)).resolve_left n
    have cnt : J.card ≤ 3 := by
      unfold J
      rw [card_sdiff_of_subset all,show L.card = 7 by decide]
      omega
    obtain ⟨p,pick⟩ := sparseBound a jh cnt
    obtain ⟨u,small⟩ := lowPair a p (a 36)
    obtain ⟨x,hx,high⟩ := pick u
    have cover : D ⊆ L ∪ J := by
      intro m hm
      by_cases h : m ∈ L
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hm,h⟩)
    have le := lower cov (Subset.refl _) jh cover x
    have eq : load L a x = chip (u%4) (a 36%4) 1 + load B a x := by
      unfold load
      rw [show L = insert 36 B by decide +kernel,sum_insert (by decide : 36 ∉ B)]
      change chip (x%4) (a 36%4) 1 + _ = _
      rw [hx]
    rw [eq,lowSame a hx] at le
    omega
  · obtain ⟨m,hm,nm⟩ := Set.not_subset.mp all
    obtain ⟨c,small⟩ := smaller hm a
    have cover : D ⊆ L.erase m ∪ H := by
      intro i hi
      rcases mem_union.mp (incl hi) with h|h
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e => nm (e ▸ hi),h⟩)
      · exact mem_union_right _ h
    obtain ⟨t,pick⟩ := highBound a
    have low (u : ℤ) : 9 ≤ load B c u + budget (u%4) (a 8%4) (a 24%4) (a 72%4) (t%4) := by
      obtain ⟨x,hx,h⟩ := pick u
      rw [← lowSame c hx]
      exact (lower cov (erase_subset _ _) (Subset.refl _) cover x).trans
        (Nat.add_le_add (small x) h)
    rcases profiles (a 8) (a 24) (a 72) t with ⟨p,h⟩|⟨p,q,h⟩
    · obtain ⟨u,ne,bound⟩ := lowSingle c p
      have le := low u
      rw [h u ne] at le
      omega
    · obtain ⟨u,bound⟩ := lowPair c p q
      have le := low u
      have hi := h u
      omega

#print axioms highBound
#print axioms sparseBound
#print axioms needTwo144
end Deletion.Digit.Tree
