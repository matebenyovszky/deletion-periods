import Histogram
/-!
# Histogram of multiplicities: kernel-checked finite cases k = 7..12

Independent of the counting argument in `Histogram.lean`: every count below is evaluated by the
kernel (`decide +kernel`) from the package definitions `spectrumValues` and `spectrumIntervals`.
The only bridge used is `multC_eq`, which rests on the package lemmas
`cardSpectrumPairsEven` and `cardSpectrumPairsOdd`. The rational-sum version uses `transfer`
from `Histogram.lean` (which does not use the counting argument).
-/
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxRecDepth 100000

namespace HistogramFinite

/-- Computable multiplicity of the index `b`. -/
def multC (a b : ℕ) : ℕ :=
  if b % 2 = 0 then (spectrumIntervals a b).card
  else if ∃ x ∈ range a, 1 ≤ x ∧ b = 2^x + 1 then 1 else 0

theorem multC_eq (a b : ℕ) : (spectrumPairs a b).card = multC a b := by
  unfold multC
  split
  · rename_i h
    rw [cardSpectrumPairsEven _ _ (Nat.even_iff.mpr h)]
  · rename_i h
    rw [cardSpectrumPairsOdd _ _ (Nat.odd_iff.mpr (by omega))]
    by_cases e : ∃ x : ℕ, 1 ≤ x ∧ x < a ∧ b = 2^x + 1
    · obtain ⟨x,h1,h2,h3⟩ := e
      rw [if_pos ⟨x,h1,h2,h3⟩,if_pos ⟨x,mem_range.mpr h2,h1,h3⟩]
    · rw [if_neg e,if_neg]
      rintro ⟨x,hx,h1,h3⟩
      exact e ⟨x,h1,mem_range.mp hx,h3⟩

/-- The full histogram statement for one `k`, for a multiplicity function `m a b`. -/
abbrev HistSpec (k : ℕ) (m : ℕ → ℕ → ℕ) : Prop :=
  (∀ j ∈ Icc 2 (k-5),
    ((spectrumValues (k-3)).filter (fun b => j ≤ m (k-3) b)).card = 5*2^(k-5-j) - 2) ∧
  ((spectrumValues (k-3)).filter (fun b => m (k-3) b = 1)).card = (k-3) + 2^(k-7) ∧
  (∀ j ∈ Ico 2 (k-5),
    ((spectrumValues (k-3)).filter (fun b => m (k-3) b = j)).card = 5*2^(k-6-j)) ∧
  ((spectrumValues (k-3)).filter (fun b => m (k-3) b = k-5)).card = 3 ∧
  ((spectrumValues (k-3)).filter (fun b => k-4 ≤ m (k-3) b)).card = 0

theorem ofComputed (k : ℕ) (h : HistSpec k multC) :
    HistSpec k (fun a b => (spectrumPairs a b).card) := by
  have e : (fun a b => (spectrumPairs a b).card) = multC := funext fun a => funext (multC_eq a)
  rw [e]
  exact h

theorem histogram7 : HistSpec 7 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 7 (by decide +kernel)
theorem histogram8 : HistSpec 8 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 8 (by decide +kernel)
theorem histogram9 : HistSpec 9 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 9 (by decide +kernel)
theorem histogram10 : HistSpec 10 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 10 (by decide +kernel)
theorem histogram11 : HistSpec 11 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 11 (by decide +kernel)
theorem histogram12 : HistSpec 12 (fun a b => (spectrumPairs a b).card) :=
  ofComputed 12 (by decide +kernel)

#print axioms histogram7
#print axioms histogram8
#print axioms histogram9
#print axioms histogram10
#print axioms histogram11
#print axioms histogram12
end HistogramFinite
end Deletion.Extremal
