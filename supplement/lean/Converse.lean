import Bridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- A conditional theorem. The four obligations in Audit are NOT axioms
   or assumed facts about any particular data file. -/
namespace Deletion
set_option autoImplicit false

def Private (U : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ m ∈ U, ∃ x : ℤ, Hits a m x ∧ ∀ n ∈ U, Hits a n x → n = m

def Good (U : Finset ℕ) : Prop := ∀ m ∈ U, 1 < m
def MIN (U : Finset ℕ) : Prop := ∃ a, Minimal U a

theorem restrict {D U : Finset ℕ} {a : ℕ → ℤ} (h : Minimal D a) (sub : U ⊆ D) :
    Private U a := by
  intro m hm
  obtain ⟨x,hx,only⟩ := h.2 m (sub hm)
  exact ⟨x,hx,fun n hn => only n (sub hn)⟩

theorem incomplete {D U : Finset ℕ} {a : ℕ → ℤ} (h : Minimal D a) (sub : U ⊂ D) :
    ¬ Covers U a := by
  intro c
  apply sub.2
  intro m hm
  obtain ⟨x,_,only⟩ := h.2 m hm
  obtain ⟨n,hn,hit⟩ := c x
  exact only n (sub.1 hn) hit ▸ hn

def Target (U : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∃ (T H G : Finset ℕ) (b : ℕ → ℤ) (L : ℕ), L ≠ 0 ∧
    (∀ m ∈ U, m ∣ L) ∧ T ⊂ U ∧ (∀ h ∈ H, Hole U a (h : ℤ)) ∧
    (∀ x : ℤ, Hole T b x → ∃ g ∈ G, x ≡ (g : ℤ) [ZMOD (L : ℤ)]) ∧
    ¬ Covers T b ∧ Test H G L

theorem escape {D U : Finset ℕ} {a : ℕ → ℤ}
    (good : Good D) (cov : Covers D a) (sub : U ⊆ D) (ok : Target U a) :
    ∃ V, V ⊂ D ∧ MIN V ∧ ¬ V ⊆ U := by
  obtain ⟨T,H,G,b,L,nz,per,prop,src,tgt,miss,test⟩ := ok
  let B := D \ U
  have eq : U ∪ B = D := Finset.union_sdiff_of_subset sub
  have out : ∀ m ∈ B, m ∉ U := fun _ h => (Finset.mem_sdiff.mp h).2
  let N := L * D.prod id
  have hn : N ≠ 0 := mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr
    (fun m hm => Nat.ne_of_gt (Nat.zero_lt_of_lt (good m hm))))
  have div : ∀ m ∈ B, m ∣ N := by
    intro m hm
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mp hm).1) _
  have unionCov : Covers (U ∪ B) a := by rw [eq]; exact cov
  obtain ⟨V,hV,⟨m,hm,hb⟩,mi⟩ := fromTest U B T H G a b L N hn
    (dvd_mul_right _ _) div per out prop unionCov src tgt miss test
  rw [eq] at hV
  exact ⟨V,hV,mi,fun sub' => out m hb (sub' hm)⟩

/-- Local reasons for refusing a union. Either it cannot be private,
or it contains a large MIN witness proper in the union or smaller
than the least allowed ambient size. -/
def Reject (b k : ℕ) (W : Finset ℕ) : Prop :=
  (¬ ∃ a, Private W a) ∨ ∃ V, V ⊆ W ∧ MIN V ∧ b < V.card ∧ (V ⊂ W ∨ V.card < k)

structure Audit (b k : ℕ) (C R : Finset (Finset ℕ)) : Prop where
  catalogue : ∀ V, Good V → V.card ≤ b → MIN V →
    (∃ a, Private V a ∧ ¬ Covers V a) → V ∈ C
  start : ∀ V ∈ C, V ∈ R
  step : ∀ W ∈ R, ∀ V ∈ C, W ∪ V ∈ R ∨ Reject b k (W ∪ V)
  finish : ∀ W ∈ R, (k ≤ W.card → ¬ MIN W) ∧
    ∀ a, Private W a → ¬ Covers W a → Target W a

theorem largeSubset {b k : ℕ} {C R : Finset (Finset ℕ)} (audit : Audit b k C R)
    {D : Finset ℕ} (good : Good D) (size : k ≤ D.card) (mini : MIN D)
    (red : ∃ T, T ⊂ D ∧ ∃ c, Covers T c) :
    ∃ V, V ⊂ D ∧ MIN V ∧ b < V.card := by
  classical
  obtain ⟨a,ma⟩ := mini
  by_contra fail
  have cat : ∀ V, V ⊂ D → MIN V → V ∈ C := by
    intro V sub m
    have le : V.card ≤ b := le_of_not_gt (fun h => fail ⟨V,sub,m,h⟩)
    exact audit.catalogue V (fun n hn => good n (sub.1 hn)) le m
      ⟨a,restrict ma sub.1,incomplete ma sub⟩
  have keep : ∀ W, W ⊆ D → ¬ Reject b k W := by
    intro W sub h
    rcases h with no|⟨V,t,m,gt,hp⟩
    · exact no ⟨a, restrict ma sub⟩
    apply fail
    refine ⟨V,⟨Finset.Subset.trans t sub,?_⟩,m,gt⟩
    intro back
    rcases hp with lt|lt
    · exact lt.2 (Finset.Subset.trans sub back)
    · exact (not_le_of_gt lt) (le_trans size (Finset.card_le_card back))
  obtain ⟨T,ts,c,ct⟩ := red
  obtain ⟨Q,qs,mq⟩ := extractMinimal ct
  have qsub : Q ⊂ D := ⟨Finset.Subset.trans qs ts.1,
    fun h => ts.2 (Finset.Subset.trans h qs)⟩
  let F := R.filter (fun W => W ⊆ D)
  have f : Q ∈ F := Finset.mem_filter.mpr ⟨audit.start Q (cat Q qsub ⟨c,mq⟩),qsub.1⟩
  obtain ⟨U,hu,maxU⟩ := Finset.exists_max_image F Finset.card ⟨Q,f⟩
  obtain ⟨ret,sub⟩ := Finset.mem_filter.mp hu
  obtain ⟨no,tests⟩ := audit.finish U ret
  have prop : U ⊂ D := by
    refine ⟨sub,?_⟩
    intro back
    have h := Finset.Subset.antisymm sub back
    subst U
    exact no size ⟨a,ma⟩
  obtain ⟨V,vs,mv,out⟩ := escape good ma.1 sub (tests a (restrict ma sub) (incomplete ma prop))
  have sub' : U ∪ V ⊆ D := Finset.union_subset sub vs.1
  have r := (audit.step U ret V (cat V vs mv)).resolve_right (keep _ sub')
  have gt : U ⊂ U ∪ V := ⟨Finset.subset_union_left,
    fun h => out (Finset.Subset.trans Finset.subset_union_right h)⟩
  exact (not_le_of_gt (Finset.card_lt_card gt)) (maxU _ (Finset.mem_filter.mpr ⟨r,sub'⟩))

#print axioms escape
#print axioms largeSubset
end Deletion

