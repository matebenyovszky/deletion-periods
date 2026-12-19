import OddCodes
import Mathlib.Data.Fintype.Prod
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {a n : ℕ} {S : Finset ℕ} {r s : ℕ → ℤ}

def Representatives (D : Finset ℕ) (rel : (ℕ → ℤ) → (ℕ → ℤ) → Prop)
    (R : Finset (ℕ → ℤ)) :=
  (∀ r ∈ R, Minimal D r) ∧ (∀ r ∈ R, ∀ s ∈ R, rel r s → r = s) ∧
  ∀ r, Covers D r → ∃ s ∈ R, rel r s

theorem codeCount (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    Fintype.card (Code n a S) = 2^a * n.factorial := by
  obtain ⟨r,_,p⟩ := minimalFamily hn odd sub many
  let e := (encode hn odd sub many (r:=r) p).2
  unfold Code
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_equiv e,
    Fintype.card_coe,indicesSize hn sub many]

lemma coverPrivate (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) (cov : Covers (family n a S) r) :
    Private (family n a S) r := by
  obtain ⟨T,ts,ma⟩ := extractMinimal cov
  have eq : T = family n a S := Finset.Subset.antisymm ts (by
    by_contra no
    exact (irreducible hn odd sub many).2.2 ⟨T,⟨ts,no⟩,r,ma.1⟩)
  subst T
  exact ma.2

theorem assignments (hn : 1 < n) (odd : Odd n) (sub : S ⊆ range a)
    (many : n-1 ≤ S.card) :
    ∃ R : Finset (ℕ → ℤ), R.card = 2^a * n.factorial ∧
      Representatives (family n a S) (Match (family n a S)) R := by
  classical
  choose f priv eq using allCodes hn odd sub many
  have same (i j : Code n a S) : Match (family n a S) (f i) (f j) ↔ i = j := by
    rw [sameCode hn odd sub many (priv i) (priv j),eq,eq]
  have inj : Function.Injective f := by
    intro i j e
    apply (same i j).mp
    rw [e]
    exact fun _ _ => Int.ModEq.refl _
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,codeCount hn odd sub many]
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact ⟨privateCovers hn odd sub many (priv i),priv i⟩
  · intro r hr s hs h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact congrArg f ((same i j).mp h)
  · intro r cov
    have pr := coverPrivate hn odd sub many cov
    let i := encode hn odd sub many pr
    exact ⟨f i,mem_image_of_mem _ (mem_univ i),
      (sameCode hn odd sub many pr (priv i)).mpr (eq i).symm⟩
#print axioms codeCount
#print axioms assignments
end Deletion.Extremal.TwoShapes
