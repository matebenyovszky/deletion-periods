import Transfer
import Mathlib.Data.Fintype.EquivFin

namespace Deletion
set_option autoImplicit false

def Test (H G : Finset ℕ) (L : ℕ) : Prop :=
  (H.Nonempty ∧ G.card = 1) ∨ ∃ p a : ℕ, Nat.Prime p ∧ p^a ∣ L ∧
    (∀ i ∈ G, ∀ j ∈ G, i ≡ j [MOD L/p]) ∧
    G.card ≤ (H.image (fun x => x % (p^a))).card

theorem pairHoles (L : ℕ) (H G : Finset ℕ) (test : Test H G L) :
    ∃ s : G → ℕ, (∀ i, s i ∈ H) ∧ Compatible L s (fun i : G => i.val) := by
  classical
  rcases test with ⟨⟨z,hz⟩,hg⟩ | ⟨p,a,hp,hL,close,hcard⟩
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hg
    subst G
    refine ⟨fun _ => z,fun _ => hz,?_⟩
    intro d _ i j _
    have hi : i.val = x := Finset.mem_singleton.mp i.property
    have hj : j.val = x := Finset.mem_singleton.mp j.property
    simp only [hi,hj,Nat.ModEq.refl]
  · let Q := H.image (fun x => x % (p^a))
    have h : Fintype.card G ≤ Fintype.card Q := by
      rw [Fintype.card_coe,Fintype.card_coe]
      exact hcard
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    have ex : ∀ i : G, ∃ x ∈ H, x % (p^a) = (e i).val :=
      fun i => Finset.mem_image.mp (e i).property
    let s (i : G) := (ex i).choose
    refine ⟨s,fun i => (ex i).choose_spec.1,primeCase hp hL _ _ ?_ ?_⟩
    · intro i j hmod
      apply e.injective
      apply Subtype.ext
      exact (ex i).choose_spec.2.symm.trans (Eq.trans hmod (ex j).choose_spec.2)
    · exact fun i j => close _ i.property _ j.property

def Hole (U : Finset ℕ) (a : ℕ → ℤ) (z : ℤ) := ¬ ∃ m ∈ U, Hits a m z

theorem fromTest (U B T H G : Finset ℕ) (a b : ℕ → ℤ) (L N : ℕ)
    (hN : N ≠ 0) (hL : L ∣ N) (hm : ∀ m ∈ B, m ∣ N)
    (per : ∀ m ∈ U, m ∣ L) (disj : ∀ m ∈ B, m ∉ U) (proper : T ⊂ U)
    (cover : Covers (U ∪ B) a)
    (source : ∀ h ∈ H, Hole U a (h : ℤ))
    (target : ∀ x : ℤ, Hole T b x → ∃ g ∈ G, x ≡ (g : ℤ) [ZMOD (L : ℤ)])
    (hole : ¬ Covers T b) (test : Test H G L) :
    ∃ V : Finset ℕ, V ⊂ U ∪ B ∧ (∃ m ∈ V, m ∈ B) ∧ ∃ c, Minimal V c := by
  obtain ⟨s,hs,hc⟩ := pairHoles L H G test
  refine transfer U B T s (fun i : G => i.val) a b hN hL hm disj proper cover ?_ ?_ hole hc
  · intro i x hx m mu hit
    have hz := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (per m mu)) hx
    exact source _ (hs i) ⟨m,mu,hz.symm.trans hit⟩
  · intro x hx
    obtain ⟨g,hg,hz⟩ := target x hx
    exact ⟨⟨g,hg⟩,hz⟩

#print axioms pairHoles
#print axioms fromTest
end Deletion

