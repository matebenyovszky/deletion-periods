import OddSpectrumFull
namespace Deletion.Extremal
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- All rational values, for actual irreducible sets of k distinct moduli.
The largest modulus is prescribed. -/
theorem reciprocalSpectrumIff (k : ℕ) (hk : 5 ≤ k) (q : ℚ) :
    (∃ D : Finset ℕ, Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k ∧
      3*2^(k-3) ∈ D ∧ (∀ m ∈ D, m ≤ 3*2^(k-3)) ∧ reciprocal D = q) ↔
    ∃ b : ℕ, ((∃ x : ℕ, 1 ≤ x ∧ x < k-3 ∧ b = 2^x + 1) ∨
      (Even b ∧ 4 ≤ b ∧ b ≤ 3 * 2^(k-3-2))) ∧
      q = 1 + 2 * ((b:ℚ)-1) / (3*2^(k-3)) := by
  have val (b : ℕ) := (memSpectrumValues (k-3) b (by omega)).trans
    (spectrumPairsNonempty (k-3) b (by omega))
  constructor
  · rintro ⟨D,g,sz,mem,upper,rfl⟩
    have e : reciprocal D ∈ (maximalSets k).image reciprocal :=
      mem_image.mpr ⟨D,(maximalSetsIff k hk D).mpr ⟨g,sz,mem,upper⟩,rfl⟩
    rw [maximalSpectrum k hk] at e
    obtain ⟨b,hb,eq⟩ := mem_image.mp e
    exact ⟨b,(val b).mp hb,eq.symm⟩
  · rintro ⟨b,hb,rfl⟩
    have e : spectrumSum (k-3) b ∈ (spectrumValues (k-3)).image (spectrumSum (k-3)) :=
      mem_image.mpr ⟨b,(val b).mpr hb,rfl⟩
    rw [← maximalSpectrum k hk] at e
    obtain ⟨D,hd,eq⟩ := mem_image.mp e
    obtain ⟨g,sz,mem,upper⟩ := (maximalSetsIff k hk D).mp hd
    exact ⟨D,g,sz,mem,upper,eq⟩

/-- The finite set witnessing a multiplicity consists exactly of the sets
in the mathematical question. Each modulus set counts once. -/
theorem reciprocalMultiplicity (k b : ℕ) (hk : 5 ≤ k) :
    ∃ F : Finset (Finset ℕ), (∀ D, D ∈ F ↔
      Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k ∧ 3*2^(k-3) ∈ D ∧
      (∀ m ∈ D, m ≤ 3*2^(k-3)) ∧
      reciprocal D = 1 + 2 * ((b:ℚ)-1) / (3*2^(k-3))) ∧
      F.card = if Even b then
        (((range (k-3)) ×ˢ (range (k-3))).filter fun p =>
          1 ≤ p.2 ∧ p.2 < p.1 ∧ 2^p.1 - 2^p.2 + 2 ≤ b ∧ b ≤ 2^p.1 + 2^p.2).card
      else if ∃ x : ℕ, 1 ≤ x ∧ x < k-3 ∧ b = 2^x + 1 then 1 else 0 := by
  refine ⟨(maximalSets k).filter (fun D => reciprocal D = spectrumSum (k-3) b),
    ?_,multiplicity k b hk⟩
  intro D
  rw [mem_filter,maximalSetsIff k hk D,spectrumSum]
  simp only [and_assoc]

#print axioms reciprocalSpectrumIff
#print axioms reciprocalMultiplicity
end
end Deletion.Extremal
