import SixPairs
namespace Deletion.Pin
set_option autoImplicit false
open Finset

/-- All other rows are confined to one lift modulo 36. -/
theorem thirtySix {D : Finset ℕ} {b : ℕ → ℤ} (s : Separate D b)
    (sub : ({2,3,6,9,18,36} : Finset ℕ) ⊆ D)
    {i j : ℕ} (hi : i ∈ D) (ni : i ∉ ({2,3,6,9,18,36} : Finset ℕ))
    (hj : j ∈ D) (nj : j ∉ ({2,3,6,9,18,36} : Finset ℕ)) :
    b i ≡ b j [ZMOD 36] := by
  have h2 := sub (by decide : 2 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have h3 := sub (by decide : 3 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have h6 := sub (by decide : 6 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have h9 := sub (by decide : 9 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have h18 := sub (by decide : 18 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have h36 := sub (by decide : 36 ∈ ({2,3,6,9,18,36} : Finset ℕ))
  have pair {p q : ℕ} (hp : p ∈ D) (np : p ≠ 2) (hq : q ∈ D) (nq : q ≠ 2) :
      b p ≡ b q [ZMOD 2] := twoAvoid
        (fun c => s 2 h2 p hp (Ne.symm np) c.symm)
        (fun c => s 2 h2 q hq (Ne.symm nq) c.symm)
  have six {p q : ℕ} (hp : p ∈ D) (np : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 6)
      (hq : q ∈ D) (nq : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 6) : b p ≡ b q [ZMOD 6] := by
    have d : (↑(3:ℕ):ℤ) ∣ 2*3 := by decide
    exact liftThree (pair h3 (by decide) h6 (by decide)) (pair h3 (by decide) hp np.1)
      (pair h3 (by decide) hq nq.1)
      (fun c => s 3 h3 6 h6 (by decide) (c.of_dvd d))
      (fun c => s 3 h3 p hp (Ne.symm np.2.1) (c.of_dvd d))
      (fun c => s 3 h3 q hq (Ne.symm nq.2.1) (c.of_dvd d))
      (s 6 h6 p hp (Ne.symm np.2.2)) (s 6 h6 q hq (Ne.symm nq.2.2))
  have alt {w : ℕ} (hw : w ∈ D) (nw : w ∉ ({2,3,6,9,18,36} : Finset ℕ)) :
      b w ≡ b 36 + 18 [ZMOD 36] := by
    simp only [mem_insert,mem_singleton] at nw
    have d : (↑(9:ℕ):ℤ) ∣ 6*3 := by decide
    have p : b 36 ≡ b w [ZMOD 18] :=
      liftThree (six h9 (by decide) h18 (by decide)) (six h9 (by decide) h36 (by decide))
        (six h9 (by decide) hw (by omega))
        (fun c => s 9 h9 18 h18 (by decide) (c.of_dvd d))
        (fun c => s 9 h9 36 h36 (by decide) (c.of_dvd d))
        (fun c => s 9 h9 w hw (by omega) (c.of_dvd d))
        (s 18 h18 36 h36 (by decide)) (s 18 h18 w hw (by omega))
    have no : ¬ b 36 ≡ b w [ZMOD 36] := s 36 h36 w hw (by omega)
    rw [Int.modEq_iff_dvd] at p no ⊢
    omega
  exact (alt hi ni).trans (alt hj nj).symm

theorem blockNine {D : Finset ℕ} (mi : MIN D)
    (sub : ({2,3,6,8,9,18,24,36,72} : Finset ℕ) ⊆ D) : False := by
  obtain ⟨b,s⟩ := existsSeparate mi
  have t := @thirtySix D b s ((by decide : ({2,3,6,9,18,36} : Finset ℕ) ⊆
    {2,3,6,8,9,18,24,36,72}).trans sub)
  have h8 : 8 ∈ D := sub (by decide)
  have h24 : 24 ∈ D := sub (by decide)
  have h72 : 72 ∈ D := sub (by decide)
  have p := t h8 (by decide) h24 (by decide)
  have q := t h8 (by decide) h72 (by decide)
  have d : (↑(8:ℕ):ℤ) ∣ 72 := by decide
  have x : ¬ b 8 ≡ b 24 [ZMOD 72] := fun c => s 8 h8 24 h24 (by decide) (c.of_dvd d)
  have y : ¬ b 8 ≡ b 72 [ZMOD 72] := fun c => s 8 h8 72 h72 (by decide) (c.of_dvd d)
  have eq : b 72 ≡ b 24 [ZMOD 72] := by
    rw [Int.modEq_iff_dvd] at p q x y ⊢
    omega
  exact s 72 h72 24 h24 (by decide) eq

#print axioms thirtySix
#print axioms blockNine
end Deletion.Pin

namespace Deletion.Digit
open Finset
def FivePairs : Prop :=
  ∀ S ∈ (powersetCard 2 smallFour).erase {4,12}, ¬ Bad 72 (divisors 72 \ S)

theorem fiveAndTwo :
    (∀ D : Finset ℕ, Good D → D.card ≤ 10 → MIN D → IRR D) ↔ FivePairs ∧ LastTen := by
  rw [sixAndTwo]
  apply and_congr_left
  intro _
  constructor
  · intro test S hs
    exact test S (mem_erase.mp hs).2
  · intro test S hs
    by_cases h : S = {4,12}
    · subst S
      intro bad
      have mi := (restore bad (by decide)
        (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).2.2)).1
      exact Pin.blockNine mi (by decide +kernel)
    exact test S (mem_erase.mpr ⟨h,hs⟩)

#print axioms fiveAndTwo
end Deletion.Digit
