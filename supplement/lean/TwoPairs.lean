import FivePairs
namespace Deletion.Pin
open Finset
set_option autoImplicit false

theorem blockFour {D : Finset ℕ} (mi : MIN D)
    (sub : ({2,4,8,9,18,24,36,72} : Finset ℕ) ⊆ D)
    (pick : ∃ d ∈ D, d = 3 ∨ d = 6 ∨ d = 12) : False := by
  obtain ⟨b,s⟩ := existsSeparate mi
  obtain ⟨d,hd,which⟩ := pick
  have dv : (d:ℤ) ∣ 8*3 := by rcases which with rfl|rfl|rfl <;> decide
  have h2 : 2 ∈ D := sub (by decide)
  have h4 : 4 ∈ D := sub (by decide)
  have h8 : 8 ∈ D := sub (by decide)
  have h24 : 24 ∈ D := sub (by decide)
  have h9 : 9 ∈ D := sub (by decide)
  have h18 : 18 ∈ D := sub (by decide)
  have h36 : 36 ∈ D := sub (by decide)
  have h72 : 72 ∈ D := sub (by decide)
  have four {i j : ℕ} (hi : i ∈ D) (ni : i ≠ 2 ∧ i ≠ 4)
      (hj : j ∈ D) (nj : j ≠ 2 ∧ j ≠ 4) : b i ≡ b j [ZMOD 4] := by
    have aux {w : ℕ} (hw : w ∈ D) (nw : w ≠ 2 ∧ w ≠ 4) : b w ≡ b 4 + 2 [ZMOD 4] := by
      have p := twoAvoid (x:=b w) (y:=b 4) (z:=b 2)
        (fun c => s 2 h2 w hw (Ne.symm nw.1) c.symm) (fun c => s 2 h2 4 h4 (by decide) c.symm)
      have q : ¬ b 4 ≡ b w [ZMOD 4] := s 4 h4 w hw (Ne.symm nw.2)
      rw [Int.modEq_iff_dvd] at p q ⊢
      omega
    exact (aux hi ni).trans (aux hj nj).symm
  have eight {i j : ℕ} (hi : i ∈ D) (ni : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 8)
      (hj : j ∈ D) (nj : j ≠ 2 ∧ j ≠ 4 ∧ j ≠ 8) : b i ≡ b j [ZMOD 8] := by
    have aux {w : ℕ} (hw : w ∈ D) (nw : w ≠ 2 ∧ w ≠ 4 ∧ w ≠ 8) : b w ≡ b 8 + 4 [ZMOD 8] := by
      have p := four h8 (by decide) hw ⟨nw.1,nw.2.1⟩
      have q : ¬ b 8 ≡ b w [ZMOD 8] := s 8 h8 w hw (Ne.symm nw.2.2)
      rw [Int.modEq_iff_dvd] at p q ⊢
      omega
    exact (aux hi ni).trans (aux hj nj).symm
  have pin {i j : ℕ} (hi : i ∈ D) (ni : i=9 ∨ i=18 ∨ i=36 ∨ i=72)
      (hj : j ∈ D) (nj : j=9 ∨ j=18 ∨ j=36 ∨ j=72) : b i ≡ b j [ZMOD 24] :=
    liftThree (eight hd (by omega) h24 (by decide)) (eight hd (by omega) hi (by omega))
      (eight hd (by omega) hj (by omega))
      (fun c => s d hd 24 h24 (by omega) (c.of_dvd dv))
      (fun c => s d hd i hi (by omega) (c.of_dvd dv))
      (fun c => s d hd j hj (by omega) (c.of_dvd dv))
      (s 24 h24 i hi (by omega)) (s 24 h24 j hj (by omega))
  have d9 : (↑(9:ℕ):ℤ) ∣ 24*3 := by decide
  have d18 : (↑(18:ℕ):ℤ) ∣ 24*3 := by decide
  apply s 72 h72 36 h36 (by decide)
  exact liftThree (pin h9 (by decide) h18 (by decide))
    (pin h9 (by decide) h72 (by decide)) (pin h9 (by decide) h36 (by decide))
    (fun c => s 9 h9 18 h18 (by decide) (c.of_dvd d9))
    (fun c => s 9 h9 72 h72 (by decide) (c.of_dvd d9))
    (fun c => s 9 h9 36 h36 (by decide) (c.of_dvd d9))
    (fun c => s 18 h18 72 h72 (by decide) (c.of_dvd d18))
    (fun c => s 18 h18 36 h36 (by decide) (c.of_dvd d18))

#print axioms blockFour
end Deletion.Pin

namespace Deletion.Digit
set_option autoImplicit false
open Finset

def core : Finset ℕ := {2,8,9,12,18,24,36,72}

theorem twoPairs (h : ∀ d : ℕ, d=3 ∨ d=6 → ¬ Bad 72 (insert d core)) : FivePairs := by
  intro S hs bad
  have which : S = {3,4} ∨ S = {4,6} ∨ S = {3,6} ∨ S = {3,12} ∨ S = {6,12} := by
    have all : ∀ T ∈ (powersetCard 2 smallFour).erase {4,12},
        T = {3,4} ∨ T = {4,6} ∨ T = {3,6} ∨ T = {3,12} ∨ T = {6,12} := by decide +kernel
    exact all S hs
  have mi := (restore bad (by decide) (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).2.2)).1
  rcases which with rfl|rfl|rfl|rfl|rfl
  · rw [show divisors 72 \ {3,4} = insert 6 core by decide +kernel] at bad
    exact h 6 (by decide) bad
  · rw [show divisors 72 \ {4,6} = insert 3 core by decide +kernel] at bad
    exact h 3 (by decide) bad
  · exact Pin.blockFour mi (by decide +kernel) ⟨12,by decide +kernel,by decide⟩
  · exact Pin.blockFour mi (by decide +kernel) ⟨6,by decide +kernel,by decide⟩
  · exact Pin.blockFour mi (by decide +kernel) ⟨3,by decide +kernel,by decide⟩

#print axioms twoPairs
end Deletion.Digit
