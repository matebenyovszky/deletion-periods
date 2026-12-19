import RhoFinal
import RhoLate144
import RhoLate288
import RhoLate432
import RhoLate576
namespace Deletion.Rho
open Finset AuditData
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem exactEmbedding (S : Finset ℕ) (k : ℕ) :
    (S.card = 9 ∧ (∃ a, Covers S a) ∧
      ∃ D : Finset ℕ, Good D ∧ MIN D ∧ D.card = k ∧ S ⊂ D) ↔
      S ∈ small ∧ initial S ≤ k := by
  constructor
  · rintro ⟨size,c,D,g,mi,rfl,sub⟩
    have mem := (shortSub g mi sub c size.le).1
    have red : Reducible D := ⟨S,sub,c⟩
    have lo : 10 < D.card := lt_of_not_ge (fun le => noShortDirect g le mi red)
    refine ⟨mem,?_⟩
    unfold initial
    split
    · exact lo
    next ne =>
      have lc : S.lcm id = 144 := by
        have h : ∀ A ∈ small, A.lcm id = 72 ∨ A.lcm id = 144 := by decide +kernel
        exact (h S mem).resolve_left ne
      by_contra! h
      by_cases eq : D.card = 11
      · have dmem := (sixIff D).mpr ⟨g,eq,mi,red⟩
        have check : ∀ T ∈ six, ∀ A ∈ small, A.lcm id = 144 → ¬ A ⊆ T := by decide +kernel
        exact check D dmem S mem lc sub.1
      exact noEarly late144 late288 late432 late576 mem lc sub g mi (by omega)
  · rintro ⟨mem,lo⟩
    obtain ⟨D,g,mi,sz,sub,_⟩ := embed mem k lo
    obtain ⟨a,ma⟩ := (seeds S mem).1
    exact ⟨smallSize S mem,⟨a,ma.1⟩,D,g,mi,sz,sub⟩
#print axioms exactEmbedding
end Deletion.Rho

