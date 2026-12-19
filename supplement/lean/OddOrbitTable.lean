import OddAffineAll
import OddEnumerate
import ExtremalCount
import Mathlib.Data.Finset.Sigma
namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Count systems, retaining their modulus sets. Affine maps preserve
every modulus, so different fibres are never identified. -/
def OrbitTable (P : Finset ℕ → Prop) (N t : ℕ) :=
  ∃ (C : Finset (Finset ℕ)) (Q : Finset ℕ → Finset (ℕ → ℤ)),
    (∀ D, D ∈ C ↔ P D) ∧
    (∀ D ∈ C, Representatives D (Affine D N) (Q D)) ∧
    (C.sigma Q).card = t

theorem totalAffine {n : ℕ} (hn : 1 < n) (odd : Odd n) (a : ℕ) :
    OrbitTable (fun D => Allowed D n ∧ Good D ∧ MIN D ∧ D.lcm id = n*2^a) (n*2^a)
      ((∑ t ∈ Ico (n-1) (a+1), a.choose t) * ((n-1).factorial / n.totient)) := by
  classical
  have pick (D : Finset ℕ) (h : D ∈ candidates n a) : ∃ Q : Finset (ℕ → ℤ), Q.card = (n-1).factorial / n.totient ∧
      Q.card * n.totient = (n-1).factorial ∧ Representatives D (Affine D (n*2^a)) Q := by
    obtain ⟨u,g,mi,lc⟩ := (exactFamilies hn odd).mp h
    exact (countForPeriod hn odd u g mi lc).2.2.2
  choose! Q card _ reps using pick
  refine ⟨candidates n a,Q,fun _ => exactFamilies hn odd,reps,?_⟩
  rw [card_sigma, sum_congr rfl card, sum_const, smul_eq_mul, count hn odd]

theorem totalExtremal (k : ℕ) (hk : 5 ≤ k) :
    OrbitTable (fun D => Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k ∧
      3*2^(k-3) ∈ D ∧ ∀ m ∈ D, m ≤ 3*2^(k-3)) (3*2^(k-3)) (2^(k-3)+2-k) := by
  classical
  obtain ⟨C,size,_,spec⟩ := countMaximizers k hk
  have pick (D : Finset ℕ) (h : D ∈ C) : ∃ Q : Finset (ℕ → ℤ), Q.card = 1 ∧
      Representatives D (Affine D (3*2^(k-3))) Q := by
    obtain ⟨irr,sz,top,_⟩ := (spec D).mp h
    have mem : D ∈ candidates 3 (k-3) := (classification Nat.prime_three (by decide : Odd 3)).mpr
      ⟨(Erdos1189.irreducible_iff D).mp irr,by omega,top⟩
    obtain ⟨_,g,mi,lc⟩ := (exactFamilies (by decide : 1 < (3:ℕ)) (by decide : Odd 3)).mp mem
    exact affinePrimePeriod Nat.prime_three (by decide : Odd 3) g mi lc
  choose! Q card reps using pick
  refine ⟨C,Q,spec,reps,?_⟩
  rw [card_sigma,sum_congr rfl card,sum_const,smul_eq_mul,size]
  simp
#print axioms totalAffine
#print axioms totalExtremal
end Deletion.Extremal.TwoShapes

