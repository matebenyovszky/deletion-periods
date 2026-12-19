import Irreducible
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
namespace Deletion.Digit
set_option autoImplicit false
open Finset
variable {σ : Type} [DecidableEq σ]

def deficit (s : ℕ → Finset σ) (T : Finset ℕ) : ℤ :=
  (T.card : ℤ) - (T.biUnion s).card

/-- An arithmetic realization of independent slots must allow one to miss
    the matched rows while preserving the residues on all retained rows. -/
def Escape (s : ℕ → Finset σ) (D : Finset ℕ) : Prop :=
  ∀ (T V : Finset ℕ), T ⊆ D → V ⊂ T →
    ∀ f : ↥(T \ V) → σ, Function.Injective f →
    (∀ m, f m ∈ s m.val \ V.biUnion s) →
    ∀ (a : ℕ → ℤ) (z : ℤ), ∃ y : ℤ,
      (∀ m ∈ V, y ≡ z [ZMOD (m:ℤ)]) ∧ ∀ m ∈ T \ V, ¬ Hits a m y

theorem growth {s : ℕ → Finset σ} {D T : Finset ℕ} (ar : Escape s D)
    (sub : T ⊆ D) (mi : MIN T) (V : Finset ℕ) (lt : V ⊂ T) :
    ∃ W ⊆ T, deficit s V < deficit s W := by
  classical
  obtain ⟨a,ma⟩ := mi
  let t (m : ↥(T \ V)) := s m.val \ V.biUnion s
  have fail : ¬ (∀ A : Finset ↥(T \ V), A.card ≤ (A.biUnion t).card) := by
    intro all
    obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp all
    apply incomplete ma lt
    intro z
    obtain ⟨y,stay,miss⟩ := ar T V sub lt f inj hit a z
    obtain ⟨m,hm,h⟩ := ma.1 y
    by_cases v : m ∈ V
    · exact ⟨m,v,(stay m v).symm.trans h⟩
    exact (miss m (mem_sdiff.mpr ⟨hm,v⟩) h).elim
  obtain ⟨A,bad⟩ := not_forall.mp fail
  let B := A.image Subtype.val
  have bs : B ⊆ T \ V := by
    intro n hn
    obtain ⟨m,_,rfl⟩ := mem_image.mp hn
    exact m.property
  have bc : B.card = A.card := card_image_of_injective A Subtype.val_injective
  have dis : Disjoint V B := disjoint_left.mpr
    (fun _ hv hb => (mem_sdiff.mp (bs hb)).2 hv)
  have incl : (V ∪ B).biUnion s ⊆ V.biUnion s ∪ A.biUnion t := by
    intro n hn
    by_cases hv : n ∈ V.biUnion s
    · exact mem_union_left _ hv
    obtain ⟨m,hm,hit⟩ := mem_biUnion.mp hn
    rcases mem_union.mp hm with mv|mb
    · exact (hv (mem_biUnion.mpr ⟨m,mv,hit⟩)).elim
    obtain ⟨l,hl,rfl⟩ := mem_image.mp mb
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_sdiff.mpr ⟨hit,hv⟩⟩)
  have le := (card_le_card incl).trans (card_union_le _ _)
  refine ⟨V ∪ B,union_subset lt.1 (fun _ h => (mem_sdiff.mp (bs h)).1),?_⟩
  unfold deficit
  rw [card_union_of_disjoint dis,bc]
  omega

theorem strictDeficit {s : ℕ → Finset σ} {D T V : Finset ℕ} (ar : Escape s D)
    (sub : T ⊆ D) (mi : MIN T) (lt : V ⊂ T) : deficit s V < deficit s T := by
  obtain ⟨U,hu,mx⟩ := exists_max_image T.powerset (deficit s) ⟨T,mem_powerset.mpr (Subset.refl _)⟩
  have us := mem_powerset.mp hu
  have eq : U = T := by
    by_contra ne
    obtain ⟨W,ws,gt⟩ := growth ar sub mi U (Finset.ssubset_iff_subset_ne.mpr ⟨us,ne⟩)
    exact (not_le_of_gt gt) (mx W (mem_powerset.mpr ws))
  obtain ⟨W,ws,gt⟩ := growth ar sub mi V lt
  exact gt.trans_le (eq ▸ mx W (mem_powerset.mpr ws))

#print axioms strictDeficit
theorem bound {s : ℕ → Finset σ} {D T : Finset ℕ} (ar : Escape s D)
    (sub : T ⊆ D) (mi : MIN T) : (T.biUnion s).card + 1 ≤ T.card := by
  have lt : (∅ : Finset ℕ) ⊂ T := by
    obtain ⟨a,ma⟩ := mi
    obtain ⟨m,hm,_⟩ := ma.1 0
    exact empty_ssubset.mpr ⟨m,hm⟩
  have h := strictDeficit ar sub mi lt
  simp [deficit] at h
  omega

theorem slack {s : ℕ → Finset σ} {D : Finset ℕ} (ar : Escape s D)
    (mi : MIN D) (red : Reducible D) : (D.biUnion s).card + 2 ≤ D.card := by
  obtain ⟨V,lt,a,c⟩ := red
  obtain ⟨T,ts,mt⟩ := extractMinimal c
  have sub : T ⊂ D := ⟨Subset.trans ts lt.1,fun rev => lt.2 (Subset.trans rev ts)⟩
  have low := bound ar sub.1 ⟨a,mt⟩
  have high := strictDeficit ar (Subset.refl _) mi sub
  unfold deficit at high
  omega

theorem equality {s : ℕ → Finset σ} {D : Finset ℕ} (ar : Escape s D)
    (g : Good D) (mi : MIN D) (eq : (D.biUnion s).card + 1 = D.card) : IRR D := by
  obtain ⟨a,ma⟩ := mi
  refine ⟨g,⟨a,ma.1⟩,fun r => ?_⟩
  have := slack ar ⟨a,ma⟩ r
  omega

#print axioms bound
#print axioms slack
#print axioms equality
end Deletion.Digit
