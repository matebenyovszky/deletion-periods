import ExtremalClassification
import ErdosBridge
namespace Deletion.Extremal
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {n a k : ℕ} {D : Finset ℕ}

lemma oddFactor (h : 3 ≤ n) : n*4 ≤ 3*2^(n-1) := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [show n+1-1 = n-1+1 by omega,pow_succ,← Nat.mul_assoc]
    omega

lemma powerOrBound (n : ℕ) (nz : n ≠ 0) : n = 2^F n ∨ n*4 ≤ 3*2^F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · left
      rw [one]
      simp [F]
    obtain ⟨p,hp,m,eq⟩ := Nat.exists_prime_and_dvd one
    have pos := Nat.pos_of_ne_zero nz
    have mp : 0 < m := Nat.pos_of_ne_zero (fun e => nz (by rw [eq,e,mul_zero]))
    have lt : m < n := by rw [eq]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt mp
    have recm := ih m lt mp.ne'
    rw [eq,Prefix.F_mul hp.pos mp,Prefix.F_prime hp,pow_add]
    by_cases two : p = 2
    · subst p
      simp only [show 2-1 = 1 by decide,pow_one]
      omega
    · right
      have h := oddFactor (show 3 ≤ p from by have := hp.one_lt; omega)
      have bound := Nat.mul_le_mul h (periodBound mp.ne')
      rwa [Nat.mul_assoc 3,show p*4*m = p*m*4 by rw [Nat.mul_right_comm]] at bound

/-- The known maximum. Only cardinality and the digit bound are
needed to rule out a pure power-of-two period. -/
theorem upper (irr : IRR D) (sz : D.card = a+3) : D.lcm id ≤ 3*2^a := by
  have b := jenkinSimpson irr.1 irr.minimal
  rcases powerOrBound _ (nonzero irr.1) with eq|hi
  · have sub : D ⊆ (range (F (D.lcm id))).image (fun i => 2^(i+1)) := by
      intro m hm
      have d : m ∣ 2^F (D.lcm id) := by
        have := (dvd_lcm hm : m ∣ D.lcm id)
        exact this.trans (dvd_of_eq eq)
      obtain ⟨i,le,mi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      have pos : 0 < i := Nat.pos_of_ne_zero (fun zero => by
        have g := irr.1 m hm
        rw [mi,zero,pow_zero] at g
        omega)
      exact mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel pos,mi]⟩
    have low := (card_le_card sub).trans card_image_le
    rw [card_range] at low
    omega
  · have le := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show F (D.lcm id) ≤ a+2 by omega)
    rw [pow_add] at le
    omega

/-- Finiteness and an exact count with the Formal Conjectures definition.
The biconditional quantifies over all finite sets, with no search cutoff. -/
theorem countMaximizers (k : ℕ) (hk : 5 ≤ k) :
    ∃ C : Finset (Finset ℕ), C.card = 2^(k-3) + 2 - k ∧ C.Nonempty ∧
      ∀ D : Finset ℕ, D ∈ C ↔ Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k ∧
        3*2^(k-3) ∈ D ∧ ∀ m ∈ D, m ≤ 3*2^(k-3) := by
  refine ⟨candidates 3 (k-3),candidateCount k hk,?_,?_⟩
  · exact ⟨_,mem_image.mpr ⟨range (k-3),mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      by rw [card_range];omega⟩,rfl⟩⟩
  · intro D
    rw [classification Nat.prime_three (by decide : Odd 3),Erdos1189.irreducible_iff]
    constructor
    · rintro ⟨irr,sz,mem⟩
      refine ⟨irr,by omega,mem,?_⟩
      intro m hm
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero irr.1)) (dvd_lcm hm)).trans (upper irr sz)
    · rintro ⟨irr,sz,mem,_⟩
      exact ⟨irr,by omega,mem⟩

theorem upperAll (k : ℕ) (hk : 5 ≤ k) (irr : Erdos1189.IsIrreducibleCoveringSet D)
    (sz : D.card = k) : ∀ m ∈ D, m ≤ 3*2^(k-3) := by
  have h := (Erdos1189.irreducible_iff D).mp irr
  intro m hm
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (nonzero h.1)) (dvd_lcm hm)).trans
    (upper h (by omega : D.card = k-3+3))

#print axioms powerOrBound
#print axioms upperAll
#print axioms countMaximizers
end Deletion.Extremal

