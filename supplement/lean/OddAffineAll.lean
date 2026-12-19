import OddAffineCount
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
variable {n a : ℕ} {D : Finset ℕ}

theorem countForPeriod (hn : 1 < n) (odd : Odd n) (u : Allowed D n)
    (g : Good D) (mi : MIN D) (lc : D.lcm id = n*2^a) :
    (∀ r, Private D r ↔ Covers D r) ∧
    (∃ Q : Finset (ℕ → ℤ), Q.card = 2^a * n.factorial ∧ Representatives D (Match D) Q) ∧
    (∃ Q : Finset (ℕ → ℤ), Q.card = (n-1).factorial ∧ Representatives D (Translates D) Q) ∧
    ∃ Q : Finset (ℕ → ℤ), Q.card = (n-1).factorial / n.totient ∧
      Q.card * n.totient = (n-1).factorial ∧ Representatives D (Affine D (n*2^a)) Q := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ((exactFamilies hn odd).mpr ⟨u,g,mi,lc⟩)
  obtain ⟨incl,many⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp incl
  exact ⟨fun _ => ⟨privateCovers hn odd sub many,coverPrivate hn odd sub many⟩,
    assignments hn odd sub many,translations hn odd sub many,affineCount hn odd sub many⟩

theorem affinePrimePeriod (hp : n.Prime) (odd : Odd n)
    (g : Good D) (mi : MIN D) (lc : D.lcm id = n*2^a) :
    ∃ Q : Finset (ℕ → ℤ), Q.card = (n-2).factorial ∧ Representatives D (Affine D (n*2^a)) Q := by
  have u : Allowed D n := by
    intro m hm
    obtain ⟨i,_,e⟩ := BinaryTail.shape hp (show m ∣ n*2^a by rw [← lc];exact dvd_lcm hm)
    exact ⟨i,e⟩
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ((exactFamilies hp.one_lt odd).mpr ⟨u,g,mi,lc⟩)
  obtain ⟨incl,many⟩ := mem_filter.mp hs
  exact primeAffine hp odd (mem_powerset.mp incl) many

#print axioms countForPeriod
#print axioms affinePrimePeriod
end Deletion.Extremal.TwoShapes

