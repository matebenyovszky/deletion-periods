import ExtremalPeriod
namespace Deletion.Extremal
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {n a i j : ℕ} {S : Finset ℕ} {x : ℤ}

def rank (S : Finset ℕ) (j : ℕ) := (S ∩ range j).card
lemma rankMono (S : Finset ℕ) (h : i ≤ j) : rank S i ≤ rank S j :=
  card_le_card (inter_subset_inter (Subset.refl _) (range_mono h))

lemma rankLT (hi : i ∈ S) (lt : i < j) : rank S i < rank S j := by
  apply card_lt_card
  refine ⟨inter_subset_inter (Subset.refl _) (range_mono lt.le),?_⟩
  intro sub
  exact (lt_irrefl i) (mem_range.mp (mem_inter.mp (sub (mem_inter.mpr ⟨hi,mem_range.mpr lt⟩))).2)

lemma rankInj (hi : i ∈ S) (hj : j ∈ S) (eq : rank S i = rank S j) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact ((rankLT hi l).ne eq).elim
  · exact e
  · exact ((rankLT hj l).ne eq.symm).elim

lemma rankExists (S : Finset ℕ) (h : i < S.card) : ∃ j ∈ S, rank S j = i := by
  have eq : S.image (rank S) = range S.card := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      apply mem_range.mpr
      exact card_lt_card ⟨inter_subset_left,fun sub =>
        (lt_irrefl _) (mem_range.mp (mem_inter.mp (sub hj)).2)⟩
    · rw [card_range,card_image_of_injOn (fun _ hx _ hy e => rankInj hx hy e)]
  exact mem_image.mp (eq.symm ▸ (mem_range.mpr h) : i ∈ S.image (rank S))

def ZeroAt (j : ℕ) (x : ℤ) := x ≡ 0 [ZMOD ((2^j:ℕ):ℤ)]
def Side (j : ℕ) (x : ℤ) := ZeroAt (j-1) x ∧ ¬ ZeroAt j x

lemma ZeroAt.down (h : ZeroAt j x) (le : i ≤ j) : ZeroAt i x :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le)) h

lemma Side.unique (hi : Side i x) (hj : Side j x) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact (hi.2 (hj.1.down (by omega))).elim
  · exact e
  · exact (hj.2 (hi.1.down (by omega))).elim

lemma sideOrZero (x : ℤ) (a : ℕ) : ZeroAt a x ∨ ∃ j, 0 < j ∧ j ≤ a ∧ Side j x := by
  induction a with
  | zero => left; simp [ZeroAt,Int.ModEq]
  | succ a ih =>
    by_cases h : ZeroAt (a+1) x
    · exact Or.inl h
    right
    rcases ih with z|⟨j,hj,le,side⟩
    · exact ⟨a+1,by omega,le_rfl,z,h⟩
    · exact ⟨j,hj,by omega,side⟩

lemma sideIff (hj : 0 < j) :
    Side j x ↔ x ≡ ((2^(j-1):ℕ):ℤ) [ZMOD ((2^j:ℕ):ℤ)] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold Side ZeroAt
  rw [Nat.succ_sub_one,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  let d : ℤ := ((2^k:ℕ):ℤ)
  have dp : 0 < d := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  change x ≡ 0 [ZMOD d] ∧ ¬ x ≡ 0 [ZMOD d*2] ↔ x ≡ d [ZMOD d*2]
  rw [Int.modEq_zero_iff_dvd,Int.modEq_zero_iff_dvd,Int.modEq_iff_dvd]
  constructor
  · rintro ⟨⟨t,rfl⟩,no⟩
    have nd : ¬ 2 ∣ t := fun v => no (mul_dvd_mul_left d v)
    rw [← show d * (1-t) = d - d*t by rw [mul_sub,mul_one]]
    exact mul_dvd_mul_left d (by omega : 2 ∣ 1-t)
  · rintro ⟨t,ht⟩
    have eq : x = d * (1-2*t) := by rw [mul_sub,mul_one,← mul_assoc,← ht];omega
    rw [eq]
    exact ⟨dvd_mul_right _ _,fun h => (by omega : ¬ 2 ∣ 1-2*t)
      (Int.dvd_of_mul_dvd_mul_left (by omega : d ≠ 0) h)⟩

#print axioms rankExists
#print axioms sideOrZero
#print axioms sideIff
end Deletion.Extremal
