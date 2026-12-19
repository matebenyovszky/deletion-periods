import Block

namespace Deletion.Block
set_option autoImplicit false
variable {e u w : ℕ} {B D V T S : Finset ℕ}

def expand (e : ℕ) (B T : Finset ℕ) :=
  if e ∈ T then T.erase e ∪ B else T

lemma memExpand (e : ℕ) (B T : Finset ℕ) (n : ℕ) :
    n ∈ expand e B T ↔ (n ∈ T ∧ n ≠ e) ∨ (n ∈ B ∧ e ∈ T) := by
  unfold expand
  split
  · next h => simp [h,and_comm]
  · constructor
    · intro hn
      have ne : n ≠ e := by
        intro he
        subst n
        contradiction
      exact Or.inl ⟨hn,ne⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · contradiction

theorem order (b : Block e u w B) (old : ∀ m ∈ D, m ∣ e*w)
    (s : S ⊆ D) (t : T ⊆ D) :
    expand e B S ⊆ expand e B T ↔ S ⊆ T := by
  constructor
  · intro h n hn
    by_cases ne : n = e
    · subst n
      have hit := (memExpand e B T _).mp
        (h ((memExpand e B S _).mpr (Or.inr ⟨b.top,hn⟩)))
      rcases hit with ⟨ht,_⟩|⟨_,ht⟩
      · exact (b.fresh b.top (old _ (t ht))).elim
      · exact ht
    · have hit := (memExpand e B T _).mp
        (h ((memExpand e B S _).mpr (Or.inl ⟨hn,ne⟩)))
      rcases hit with ⟨ht,_⟩|⟨hb,_⟩
      · exact ht
      · exact (b.fresh hb (old _ (s hn))).elim
  · intro h n hn
    apply (memExpand e B T _).mpr
    rcases (memExpand e B S _).mp hn with ⟨hs,ne⟩|⟨hb,he⟩
    · exact Or.inl ⟨h hs,ne⟩
    · exact Or.inr ⟨hb,h he⟩

theorem imageMin (b : Block e u w B) (old : ∀ m ∈ D, m ∣ e*w)
    (sub : T ⊆ D) (mi : MIN T) : MIN (expand e B T) := by
  unfold expand
  split
  next h =>
    apply b.forward (fun m hm => old m (sub (Finset.mem_erase.mp hm).2)) (Finset.notMem_erase _ _)
    rwa [Finset.insert_erase h]
  exact mi

/-- The order on all minimal subsystems is preserved and reflected.
The equivalence allows a new residue assignment on every subset. -/
theorem correspondence (b : Block e u w B) (old : ∀ m ∈ D, m ∣ e*w)
    (he : e ∈ D) (V : Finset ℕ) :
    (V ⊆ expand e B D ∧ MIN V) ↔
      ∃ T ⊆ D, MIN T ∧ expand e B T = V := by
  classical
  constructor
  · rintro ⟨sub,mi⟩
    let A := V \ B
    let W := V ∩ B
    have sa : A ⊆ D.erase e := by
      intro n hn
      obtain ⟨nv,nb⟩ := Finset.mem_sdiff.mp hn
      rcases (memExpand e B D n).mp (sub nv) with ⟨nd,ne⟩|⟨hb,_⟩
      · exact Finset.mem_erase.mpr ⟨ne,nd⟩
      · exact (nb hb).elim
    have ao : A ⊆ D := fun _ h => (Finset.mem_erase.mp (sa h)).2
    have ae : e ∉ A := fun h => (Finset.mem_erase.mp (sa h)).1 rfl
    have eq : A ∪ W = V := by
      ext n
      simp only [A,W,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    by_cases ne : W.Nonempty
    · have sw : W ⊆ B := fun _ h => (Finset.mem_inter.mp h).2
      have mini : MIN (A ∪ W) := eq.symm ▸ mi
      obtain ⟨full,m⟩ := b.backward (fun n hn => old n (ao hn)) ae sw ne mini
      refine ⟨insert e A,Finset.insert_subset he ao,m,?_⟩
      rw [expand,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert ae,← full]
      exact eq
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      rw [empty,Finset.union_empty] at eq
      refine ⟨A,ao,eq.symm ▸ mi,?_⟩
      rwa [expand,if_neg ae]
  · rintro ⟨T,sub,mi,rfl⟩
    exact ⟨(b.order old sub (Finset.Subset.refl _)).mpr sub,b.imageMin old sub mi⟩

#print axioms order
#print axioms correspondence
end Deletion.Block
