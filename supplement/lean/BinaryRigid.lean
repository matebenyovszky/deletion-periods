import BinaryCount
import BinaryLevels
import BinaryTail
import Nine

namespace Deletion.BinaryTail
open Finset
set_option autoImplicit false

/-- All distinct minimal covers with period p times a power of two,
p an odd prime, meet the digit bound with equality and are irreducible. -/
theorem rigidity {D : Finset ℕ} {p a : ℕ} (hp : p.Prime) (odd : Odd p)
    (g : Good D) (mi : MIN D) (lc : D.lcm id = p*2^a) :
    D.card = a+p ∧ IRR D := by
  obtain ⟨step,lev,shape,k,hk,maxi⟩ := levels hp odd g lc
  have dv : ∀ m ∈ D, m ∣ p*2^a := by rw [← lc]; exact fun _ hm => dvd_lcm hm
  have cp := Nat.coprime_two_right.mpr odd
  obtain ⟨r,ma⟩ := mi
  let b (m : ℕ) := if h : m ∈ D then (ma.2 m h).choose else 0
  have priv : ∀ i ∈ D, Hits r i (b i) ∧ ∀ j ∈ D, Hits r j (b i) → j = i := by
    intro i hi
    unfold b
    rw [dif_pos hi]
    exact (ma.2 i hi).choose_spec
  have active (m : ℕ) (hm : m ∈ D) (j : ℕ) (lt : j < lev m) :
      OpenAt D r p j (b m) := by
    intro n hn d hit
    have eq := (priv m hm).2 n hn hit
    subst n
    have factor : 2^lev m ∣ m := by
      rcases (shape m hm).2 with h|h
      · exact dvd_of_eq h.symm
      · exact dvd_trans (dvd_mul_left _ _) (dvd_of_eq h.symm)
    have h := (cp.symm.pow_left (lev m)).dvd_of_dvd_mul_left (dvd_trans factor d)
    have low := Nat.le_of_dvd (pow_pos (by decide : 0 < (2:ℕ)) j) h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).not_ge low
  have bound : D.card ≤ a+p := by
    apply countRows hp cp shape priv (b k)
    intro m hm j hj
    have le := (shape m hm).1
    exact unique odd dv ma.1 step (active k hk j (by omega)) (active m hm j (by omega))
  have w : Digit.F (D.lcm id)+1 = a+p := by rw [lc,weight hp]
  have low := Digit.jenkinSimpson g ⟨r,ma⟩
  exact ⟨by omega,Digit.tight g ⟨r,ma⟩ (by omega)⟩

theorem noSlack {D : Finset ℕ} {p a : ℕ} (hp : p.Prime) (odd : Odd p)
    (g : Good D) (mi : MIN D) (lc : D.lcm id = p*2^a)
    (slack : Digit.F (D.lcm id) + 2 ≤ D.card) : False := by
  have eq := (rigidity hp odd g mi lc).1
  have w : Digit.F (D.lcm id)+1 = a+p := by rw [lc,weight hp]
  omega

#print axioms rigidity
#print axioms noSlack
end Deletion.BinaryTail
