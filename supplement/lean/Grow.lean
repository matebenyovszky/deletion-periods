import BlockOrder
import Seed

namespace Deletion
set_option autoImplicit false
open Block

structure Pair (S D : Finset ℕ) : Prop where
  good : Good D
  sub : S ⊂ D
  sm : MIN S
  dm : MIN D
  only : ∀ V ⊆ D, MIN V → V = S ∨ V = D

theorem Pair.base : Pair Seed.S Seed.D := by
  refine ⟨?_,?_,⟨_,Seed.smallMin⟩,⟨_,Seed.fullMin⟩,?_⟩
  · unfold Good Seed.D
    decide +kernel
  · exact Finset.erase_ssubset (by unfold Seed.D; decide +kernel)
  · exact fun V sub => (Seed.classification V sub).mp

/-- Only the larger of the two minimal sets grows. -/
theorem Pair.split {S D : Finset ℕ} (p : Pair S D)
    {e u w : ℕ} {B : Finset ℕ} (b : Block e u w B)
    (old : ∀ m ∈ D, m ∣ e*w) (he : e ∈ D) (miss : e ∉ S) (gb : Good B) :
    Pair S (expand e B D) ∧ (expand e B D).card = D.card - 1 + u := by
  have fixS : expand e B S = S := if_neg miss
  have ss : expand e B S ⊂ expand e B D :=
    ⟨(b.order old p.sub.1 (Finset.Subset.refl _)).mpr p.sub.1,
     fun h => p.sub.2 ((b.order old (Finset.Subset.refl _) p.sub.1).mp h)⟩
  rw [fixS] at ss
  refine ⟨⟨?_,ss,p.sm,b.imageMin old (Finset.Subset.refl _) p.dm,?_⟩,?_⟩
  · intro m hm
    rcases (memExpand e B D m).mp hm with ⟨md,_⟩|⟨mb,_⟩
    · exact p.good m md
    · exact gb m mb
  · intro V vs vm
    obtain ⟨T,ts,tm,rfl⟩ := (b.correspondence old he V).mp ⟨vs,vm⟩
    rcases p.only T ts tm with rfl|rfl
    · exact Or.inl fixS
    · exact Or.inr rfl
  · have dis : Disjoint (D.erase e) B := Finset.disjoint_left.mpr
      (fun m md mb => b.fresh mb (old m (Finset.mem_erase.mp md).2))
    rw [expand,if_pos he,Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem he,b.size]

def Binary (a : ℕ) : Finset ℕ := {a*2,(a*9)*2}

theorem binaryBlock (a : ℕ) (ha : 0 < a) : Block (a*9) 2 5 (Binary a) := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : a*2 ≠ a*9*2 := by omega
    simp [Binary,h]
  · simp [Binary]
  · intro m hm
    simp only [Binary, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨a,9,rfl,rfl,by decide⟩
    · exact ⟨a*9,1,by omega,rfl,by decide⟩

theorem grow (n : ℕ) : ∃ (D : Finset ℕ) (a : ℕ),
    Pair Seed.S D ∧ D.card = 12+n ∧ 0 < a ∧ a*9 ∈ D ∧ a*9 ∉ Seed.S ∧
    ∀ m ∈ D, m ∣ a*9*5 := by
  induction n with
  | zero =>
    refine ⟨Seed.D,4,Pair.base,?_,by decide,?_,?_,?_⟩
    all_goals (simp only [Seed.S,Seed.D]; decide +kernel)
  | succ n ih =>
    obtain ⟨D,a,p,card,ha,he,miss,old⟩ := ih
    have gb : Good (Binary a) := by
      intro m hm
      simp only [Binary,Finset.mem_insert,Finset.mem_singleton] at hm
      omega
    have b := binaryBlock a ha
    obtain ⟨q,len⟩ := p.split b old he miss gb
    refine ⟨expand (a*9) (Binary a) D,a*2,q,by omega,by omega,?_,?_,?_⟩
    · rw [show a*2*9 = a*9*2 by omega]
      exact (memExpand _ _ _ _).mpr (Or.inr ⟨b.top,he⟩)
    · intro hs
      rw [show a*2*9 = a*9*2 by omega] at hs
      exact b.fresh b.top (old _ (p.sub.1 hs))
    · intro m hm
      rcases (memExpand _ _ _ _).mp hm with ⟨md,_⟩|⟨mb,_⟩
      · rw [show a*2*9*5 = (a*9*5)*2 by omega]
        exact dvd_mul_of_dvd_left (old m md) _
      · rw [show a*2*9*5 = (a*9*2)*5 by omega]
        exact dvd_mul_of_dvd_left (b.divides mb) _

#print axioms grow
end Deletion
