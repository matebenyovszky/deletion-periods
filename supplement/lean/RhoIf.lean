import RhoSpectrum
import RhoStep120
import RhoStep144
import RhoStep216
import RhoStep288
import AuditOne
namespace Deletion.Rho
open Finset AuditData
set_option autoImplicit false

theorem sixIfOne (p : AtPeriod 120) (D : Finset ℕ) :
    D ∈ six ↔ Good D ∧ D.card = 11 ∧ MIN D ∧ Reducible D := by
  constructor
  · intro h
    obtain ⟨g,sz,mi,red,_⟩ := sixPositive.2 D h
    exact ⟨g,sz,mi,red⟩
  · rintro ⟨g,sz,mi,red⟩
    exact sixOnly (oneLeft p) step120 step144 step216 step288 g mi sz red

theorem notTenIfOne (p : AtPeriod 120) : ¬ Occurs 11 10 := by
  rintro ⟨D,g,mi,size,⟨T,ts,sz,c⟩,lo⟩
  have prop : T ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun eq => by rw [eq] at sz;omega⟩
  have mem := (sixIfOne p D).mpr ⟨g,size,mi,T,prop,c⟩
  obtain ⟨S,sub,eq,cover⟩ := (sixPositive.2 D mem).2.2.2.2.1
  have := lo S sub cover
  omega

theorem spectrumIfOne (p : AtPeriod 120) (k r : ℕ) :
    Occurs k r ↔ (5 ≤ k ∧ r = k) ∨ (k = 11 ∧ r = 9) ∨ (12 ≤ k ∧ 9 ≤ r ∧ r ≤ k) := by
  by_cases eq : (k,r) = (11,10)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [notTenIfOne p]
  exact rhoSpectrum eq

#print axioms sixIfOne
#print axioms notTenIfOne
#print axioms spectrumIfOne
end Deletion.Rho

