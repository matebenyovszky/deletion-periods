import OddSaturated
import BinaryLevels

/- Theorem 8, upper bound and equality obstruction.
   Built over the publicly archived P1 v2 modules. -/
namespace Deletion.Period
open Finset Digit
set_option autoImplicit false
set_option maxHeartbeats 1500000

lemma pointwise (p : ℕ) (h : 5 ≤ p) : 16*p ≤ 9 * 2^(p-1) := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [show p+1-1 = p-1+1 by omega, pow_succ]
    omega

/-- All exceptions to the 9/16 bound divide three times a power of two. -/
theorem dichotomy (N : ℕ) (pos : 0 < N) :
    16*N ≤ 9*2^(F N) ∨ ∃ a : ℕ, N = 2^a ∨ N = 3*2^a := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases one : N = 1
    · exact Or.inr ⟨0,Or.inl one⟩
    obtain ⟨p,hp,m,eq⟩ := Nat.exists_prime_and_dvd one
    subst N
    have mp : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at pos)
    have less : m < p*m := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mp
    rw [Prefix.F_mul hp.pos mp, Prefix.F_prime hp,pow_add]
    by_cases big : 5 ≤ p
    · left
      have u := Nat.mul_le_mul (pointwise p big) (periodBound mp.ne')
      rw [Nat.mul_assoc, Nat.mul_assoc] at u
      exact u
    have lo := hp.two_le
    have par := hp.eq_two_or_odd
    have alt : p = 2 ∨ p = 3 := by omega
    rcases ih m less mp with b | ⟨a,ha⟩
    · left
      rcases alt with rfl|rfl <;> norm_num <;> omega
    · rcases alt with rfl|rfl
      · right
        refine ⟨a+1,?_⟩
        rcases ha with rfl|rfl
        · exact Or.inl (pow_succ' _ _).symm
        · right
          rw [pow_succ',Nat.mul_left_comm]
      · rcases ha with rfl|rfl
        · exact Or.inr ⟨a,Or.inr rfl⟩
        · left
          rw [Prefix.F_mul (by decide : 0 < 3) (Nat.two_pow_pos a),
            Prefix.F_prime Nat.prime_three, Prefix.F_pow (by decide : 0 < 2),
            Prefix.F_prime Nat.prime_two, pow_add]
          norm_num
          omega

theorem privateBound {T : Finset ℕ} (g : Good T) (mi : MIN T)
    {r : ℕ → ℤ} (pr : Private T r) (hole : ¬ Covers T r) :
    T.lcm id ≤ 9 * 2^(T.card-5) ∧
    (T.lcm id = 9 * 2^(T.card-5) → IRR T) := by
  have js := jenkinSimpson g mi
  have b : 16*(T.lcm id) ≤ 9*2^(F (T.lcm id)) := by
    rcases dichotomy _ (Nat.pos_of_ne_zero (nonzero g)) with h|⟨a,e⟩
    · exact h
    · exfalso
      apply hole
      apply Extremal.TwoShapes.saturated (by decide : 1 < 3) (by decide) g _ mi pr
      intro m hm
      have dv : m ∣ T.lcm id := dvd_lcm hm
      have v : T.lcm id ∣ 3*2^a := by
        rcases e with e|e
        · rw [e]; exact dvd_mul_left _ _
        · rw [e]
      obtain ⟨i,_,shape⟩ := BinaryTail.shape Nat.prime_three (dvd_trans dv v)
      exact ⟨i,shape⟩
  have ident : 9 * 2^(T.card-5+4) = 16 * (9 * 2^(T.card-5)) := by
    rw [pow_add]; omega
  constructor
  · have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show F (T.lcm id) ≤ T.card-5+4 by omega)
    omega
  · intro eq
    apply tight g mi
    by_contra ne
    have h := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
        (show F (T.lcm id) < T.card-5+4 by omega)
    omega

theorem properBound {D T : Finset ℕ} (g : Good D) (mi : MIN D)
    (sub : T ⊂ D) (mt : MIN T) :
    T.lcm id ≤ 9 * 2^(T.card-5) ∧
    (T.lcm id = 9 * 2^(T.card-5) → IRR T) := by
  obtain ⟨r,h⟩ := mi
  exact privateBound (fun m hm => g m (sub.1 hm)) mt (restrict h sub.1) (incomplete h sub)

#print axioms privateBound
#print axioms properBound
end Deletion.Period
