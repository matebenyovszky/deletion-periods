import OddEnumerate
import AuditSmall

namespace Deletion.Extremal.TwoShapes
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {a n i j : ℕ} {S : Finset ℕ} {r : ℕ → ℤ} {x y : ℤ}

def Unhit (S : Finset ℕ) (n a : ℕ) (r : ℕ → ℤ) (j : ℕ) (x : ℤ) :=
  ∀ i < j, (2^i ∈ family n a S → ¬ Hits r (2^i) x) ∧
    (n*2^i ∈ family n a S → ¬ Hits r (n*2^i) x)

lemma Unhit.down (h : Unhit S n a r j x) (le : i ≤ j) : Unhit S n a r i x :=
  fun k hk => h k (hk.trans_le le)

lemma beforeRow (hn : 1 < n) (odd : Odd n) {m : ℕ}
    (which : m = 2^j ∨ m = n*2^j)
    (priv : ∀ l ∈ family n a S, Hits r l x → l = m) : Unhit S n a r j x := by
  intro i lt
  have dv : 2^j ∣ m := by
    rcases which with e|e
    · exact dvd_of_eq e.symm
    · exact e.symm ▸ (dvd_mul_left _ _)
  have no : ¬ 2^j ∣ (2^i:ℕ) := by
    intro t
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) lt).not_ge
      (Nat.le_of_dvd (Nat.two_pow_pos i) t)
  constructor
  · intro hm hit
    exact no ((priv _ hm hit).symm ▸ dv)
  · intro hm hit
    exact no (((Nat.coprime_two_left.mpr odd).pow_left j).dvd_of_dvd_mul_left
      (show 2^j ∣ n * 2^i from (priv _ hm hit).symm ▸ dv))

lemma privateMixed (hn : 1 < n) (odd : Odd n) (pr : Private (family n a S) r)
    (mem : n*2^j ∈ family n a S) :
    ∃ z, Unhit S n a r j z ∧ Hits r (n*2^j) z ∧
      (2^j ∈ family n a S → ¬ Hits r (2^j) z) := by
  obtain ⟨z,h,t⟩ := pr _ mem
  refine ⟨z,beforeRow hn odd (Or.inr rfl) t,h,?_⟩
  intro hm hit
  have d : n ∣ 2^j := ⟨_,t _ hm hit⟩
  exact hn.ne' (((Nat.coprime_two_right.mpr odd).pow_right j).eq_one_of_dvd d)

def Same (j : ℕ) (x y : ℤ) := x ≡ y [ZMOD ((2^j:ℕ):ℤ)]

lemma sameHalf {z : ℤ} (hx : Same (j-1) z x) (hy : Same (j-1) z y)
    (nx : ¬ Same j z x) (ny : ¬ Same j z y) : Same j x y := by
  cases j with
  | zero => simp [Same,Int.ModEq]
  | succ k =>
    unfold Same at *
    simp only [Nat.succ_sub_one] at hx hy
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at nx ny ⊢
    obtain ⟨u,hu⟩ := hx.dvd
    obtain ⟨v,hv⟩ := hy.dvd
    let d := ((2^k:ℕ):ℤ)
    have ou : ¬ 2 ∣ u := fun h =>
      nx (Int.modEq_iff_dvd.mpr (hu ▸ (mul_dvd_mul_left d h) : d*2 ∣ x-z))
    have ov : ¬ 2 ∣ v := fun h =>
      ny (Int.modEq_iff_dvd.mpr (hv ▸ (mul_dvd_mul_left d h) : d*2 ∣ y-z))
    rw [Int.modEq_iff_dvd,show y-x = (y-z)-(x-z) by omega,hv,hu,← Int.mul_sub]
    exact mul_dvd_mul_left d (by omega : 2 ∣ v-u)

lemma hitMixed (hn : 1 < n) (odd : Odd n) (h : Hits r (n*2^j) x)
    (bin : Same j x y) (t : tag n x = tag n y) : Hits r (n*2^j) y := by
  have eq : x ≡ y [ZMOD (n:ℤ)] :=
    ((tagIff hn (tagLT hn y)).mp t).trans ((tagIff hn (tagLT hn y)).mp rfl).symm
  have e : x ≡ y [ZMOD ((n*2^j:ℕ):ℤ)] := by
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by
      simpa using (Nat.coprime_two_right.mpr odd).pow_right j)).mp ⟨eq,bin⟩
  exact e.symm.trans h

#print axioms privateMixed
#print axioms sameHalf
#print axioms hitMixed
end Deletion.Extremal.TwoShapes
