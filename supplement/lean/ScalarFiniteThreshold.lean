import ScalarFinite

namespace Deletion
set_option autoImplicit false

/-- Sharp threshold for Öztürk's question 10.4. Some assignment of the
distinct moduli is a minimal covering system, while a proper subset can
cover with fresh residues, exactly at the cardinalities at least eleven. -/
theorem ozturk104_iff (k : ℕ) :
    (∃ D : Finset ℕ, D.card = k ∧ Good D ∧ MIN D ∧ Reducible D) ↔ 11 ≤ k := by
  constructor
  · rintro ⟨D,sz,g,mi,red⟩
    by_contra no
    exact (Digit.Scalar.exclusion D g (by omega) mi).2.2 red
  · exact ozturk104 k

/-- Equivalently, every set of the given size which supports a minimal
display is irreducible if and only if the size is at most ten. -/
theorem allMinimal_iff (k : ℕ) :
    (∀ D : Finset ℕ, D.card = k → Good D → MIN D → IRR D) ↔ k ≤ 10 := by
  constructor
  · intro test
    by_contra no
    obtain ⟨D,sz,g,mi,red⟩ := ozturk104 k (by omega)
    exact (test D sz g mi).2.2 red
  · intro h D sz g mi
    exact Digit.Scalar.exclusion D g (by omega) mi

#print axioms ozturk104_iff
#print axioms allMinimal_iff
end Deletion
