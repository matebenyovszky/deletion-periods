import BinaryRestriction
import BinarySeeds
import ScalarFinite
namespace Deletion.BinarySizes
open Finset Digit
set_option autoImplicit false
variable {D T : Finset ℕ} {a c : ℕ → ℤ} {r s : ℕ}

theorem finiteCover (T : Finset ℕ) (c : ℕ → ℤ) (N : ℕ) (pos : 0 < N)
    (test : ∀ i : Fin N, ∃ m ∈ T, m ∣ N ∧ (i.val:ℤ) % m = c m % m) :
    Covers T c := by
  intro z
  have p := Int.natCast_pos.mpr pos
  have lo := Int.emod_nonneg z p.ne'
  have hi := Int.emod_lt_of_pos z p
  obtain ⟨m,hm,dv,hit⟩ := test ⟨(z%(N:ℤ)).toNat,by omega⟩
  have eq : z ≡ ((z%(N:ℤ)).toNat:ℤ) [ZMOD (N:ℤ)] := by
    rw [Int.toNat_of_nonneg lo]
    exact (Int.emod_emod _ _).symm
  exact ⟨m,hm,(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) eq).trans hit⟩

theorem certificate (D : Finset ℕ) (a : ℕ → ℤ) (w : ℕ → ℤ) (N : ℕ) (pos : 0 < N)
    (test : ∀ i : Fin N, ∃ m ∈ D, m ∣ N ∧ (i.val:ℤ) % m = a m % m)
    (priv : ∀ m ∈ D, w m % m = a m % m ∧ ∀ n ∈ D, w m % n = a n % n → n = m)
    (good : ∀ m ∈ D, 1 < m) (small : D.card ≤ 10) :
    IRR D ∧ Covers D a := by
  have cov := finiteCover D a N pos test
  exact ⟨Deletion.Digit.Scalar.exclusion D good small
    ⟨a,cov,fun m hm => ⟨w m,priv m hm⟩⟩,cov⟩

theorem freeLower (g : Good D) (bound : r ≤ 8)
    (check : ∀ n ∈ fourPeriods, F n + 1 < r →
      ((divisors n) ∩ D).card < F n + 1) :
    ∀ T ⊆ D, ∀ b, Covers T b → r ≤ T.card := by
  intro T ts b cv
  by_contra less
  obtain ⟨U,us,mi⟩ := extractMinimal cv
  have sub := Subset.trans us ts
  have sz := card_le_card us
  obtain ⟨per,inc,wt⟩ := seven (show Good U from fun n hn => g n (sub hn)) ⟨b,mi⟩ (by omega)
  exact (check _ per (by omega)).not_ge (wt.trans (card_le_card (subset_inter inc sub)))

theorem fixedLower (N : ℕ) (sz : s ≤ D.card)
    (check : ∀ T ∈ powersetCard (s-1) D, ∃ i : Fin N, ∀ m ∈ T, (i.val:ℤ)%m ≠ c m%m) :
    ∀ T ⊆ D, Covers T c → s ≤ T.card := by
  intro T ts cv
  by_contra no
  obtain ⟨U,inc,sub,cnt⟩ := exists_subsuperset_card_eq ts (by omega : T.card ≤ s-1) (by omega)
  obtain ⟨i,miss⟩ := check _ (mem_powersetCard.mpr ⟨sub,cnt⟩)
  obtain ⟨m,hm,hx⟩ := cv i.val
  exact miss m (inc hm) hx

#print axioms certificate
#print axioms freeLower
#print axioms fixedLower
end Deletion.BinarySizes
